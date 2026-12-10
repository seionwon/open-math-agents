"""Share completed 32-bit samples and compute the remaining quotients at byte precision."""
import argparse,subprocess,time
from pathlib import Path
import grid_modular_decode as full
import grid_triangular_decode as triangular
from grid_modular_decode import specs
from grid_triangular_decode import shape,read_sample


def reduce_sample(folder,target,n,nx,ny,a,b,mask):
    raw=read_sample(folder,n,nx,ny,a,b)
    lines=[f'{n} {nx} {a} {ny} {b}']
    lines.extend(' '.join(format(x&mask,'x') for x in row) for row in raw)
    target.write_text('\n'.join(lines)+'\n')


def run(n,bits,threads):
    base=Path(__file__).resolve().parent
    short=base/f'grid-mod{1<<bits}-{n}';short.mkdir(exist_ok=True)
    higher=base/f'grid-mod32-{n}'
    x,y,xs,ys=specs(n);tasks=[]
    for a,count in reversed(list(zip(xs,shape(n)))):
        for b in reversed(ys[:count]):
            sample=f'r-{a}-{b}.txt'
            if not (short/sample).exists() and not (higher/sample).exists():
                tasks.extend([str(a),str(b)])
    if tasks:
        import os
        env=dict(os.environ,GRID_HIGHER_PRECISION=str(higher))
        with (short/'transfer.log').open('a') as log:
            proc=subprocess.Popen([str(base/f'grid_compact_{bits}'),str(n),str(x),str(y),str(threads),str(short/'r-'),*tasks],
                                  stdout=log,stderr=log,env=env)
            try:
                while proc.poll() is None:
                    if (base/'quota-stop').exists():return
                    time.sleep(1)
                if proc.returncode!=0:raise RuntimeError('compact transfer failed')
            finally:
                if proc.poll() is None:proc.terminate();proc.wait()
    mask=(1<<bits)-1
    for a,count in zip(xs,shape(n)):
        for b in ys[:count]:
            name=f'r-{a}-{b}.txt'
            if (higher/name).exists():
                if (short/name).exists():
                    old=read_sample(short,n,x,y,a,b)
                    ref=read_sample(higher,n,x,y,a,b)
                    assert old==[[z&mask for z in row] for row in ref]
                else:reduce_sample(higher,short/name,n,x,y,a,b,mask)
            elif not (short/name).exists():
                print('awaiting',name,flush=True);return
    full.MASK=mask;triangular.MASK=mask
    r,t=triangular.recover(n,short)
    from csv import writer
    target=base/f'grid-{n}-mod-{1<<bits}.csv'
    with target.open('w',newline='') as f:
        out=writer(f,lineterminator='\n');out.writerow(('x_degree','y_degree',f'tutte_coefficient_mod_{1<<bits}'))
        for i,row in enumerate(t):
            out.writerows((i,j,z) for j,z in enumerate(row) if z)
    print('reconstructed and checked every sample',n,bits,sum(shape(n)),'nonzero',sum(bool(z) for row in t for z in row),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('side',type=int);p.add_argument('bits',type=int,choices=(8,16));p.add_argument('threads',type=int)
    a=p.parse_args();run(a.side,a.bits,a.threads)
