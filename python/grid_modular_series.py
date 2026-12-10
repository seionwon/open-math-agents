"""Calculate full mod-2^32 coefficient tables, resuming at complete quotient samples."""
from pathlib import Path
import argparse
import subprocess
import time
from grid_modular_decode import specs,write
root=Path(__file__).resolve().parent

def run(n,reference=None):
    nx,ny,xs,ys=specs(n)
    folder=root/f'grid-mod32-{n}';folder.mkdir(exist_ok=True)
    pending=[]
    for a in xs:
        for b in ys:
            path=folder/f'r-{a}-{b}.txt'
            if path.exists():
                lines=path.read_text().splitlines()
                if tuple(map(int,lines[0].split()))!=(n,nx,a,ny,b) or len(lines)!=ny+1:raise ValueError(f'bad partial sample {path}')
            else:pending.extend([str(a),str(b)])
    print(n,'quotient shape',nx,ny,'remaining samples',len(pending)//2,flush=True)
    if pending:
        with (folder/'transfer.log').open('a') as log:
            p=subprocess.Popen([str(root/'grid_modular_polynomial'),str(n),str(nx),str(ny),'7',str(folder/'r-'),*pending],stdout=log,stderr=log)
            try:
                while p.poll() is None:
                    if (root/'quota-stop').exists():raise SystemExit(0)
                    time.sleep(2)
                if p.returncode:raise RuntimeError(f'transfer returned {p.returncode}')
            finally:
                if p.poll() is None:p.terminate();p.wait()
    dest=root/f'grid-{n}-mod32.csv'
    write(n,folder,dest,reference)
    return dest

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sides',nargs='+',type=int);p.add_argument('--wait-for',type=Path)
    a=p.parse_args()
    while a.wait_for and not a.wait_for.exists():
        if (root/'quota-stop').exists():raise SystemExit
        time.sleep(5)
    for n in a.sides:
        if (root/'quota-stop').exists():break
        run(n,root.parent/f'tutte-{n}.csv' if n<=13 else None)
