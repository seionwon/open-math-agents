"""Resume exactly the quotient samples required by the grid isoperimetric bound."""
from pathlib import Path
import argparse
import subprocess
import time
from grid_modular_decode import specs,write
from grid_triangular_decode import shape,recover,read_sample
root=Path(__file__).resolve().parent

def run(n,threads):
    nx,ny,xs,ys=specs(n)
    folder=root/f'grid-mod32-{n}';folder.mkdir(exist_ok=True)
    pairs=[]
    for a,bound in zip(xs,shape(n)):
        for b in ys[:bound]:
            if (folder/f'r-{a}-{b}.txt').exists():read_sample(folder,n,nx,ny,a,b)
            else:pairs.extend([str(a),str(b)])
    print(n,'isoperimetric columns',shape(n),'missing',len(pairs)//2,flush=True)
    if pairs:
        with (folder/'transfer.log').open('a') as out:
            p=subprocess.Popen([str(root/'grid_modular_polynomial'),str(n),str(nx),str(ny),str(threads),str(folder/'r-'),*pairs],stdout=out,stderr=out)
            try:
                while p.poll() is None:
                    if (root/'quota-stop').exists():return
                    time.sleep(2)
                if p.returncode:raise RuntimeError(f'frontier transfer returned {p.returncode}')
            finally:
                if p.poll() is None:p.terminate();p.wait()
    if not (root/'quota-stop').exists():
        write(n,folder,root/f'grid-{n}-mod32.csv',decoder=recover)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('n',type=int);p.add_argument('--threads',type=int,default=7)
    a=p.parse_args();run(a.n,a.threads)
