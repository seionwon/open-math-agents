"""Sparse Newton interpolation for the squared-grid rank/nullity support modulo 2^32."""
from math import isqrt
from grid_modular_decode import MASK,Interpolation,modulus,mul,rem,shift_minus_one,specs

def max_cycles(rank):
    # ceil(2 sqrt(rank+1)) computed exactly as 1+floor(sqrt(4(rank+1)-1)).
    return rank+1-isqrt(4*(rank+1)-1)

def shape(n):
    nx,ny,xs,ys=specs(n)
    return [max_cycles(n*n-1-a*nx)//ny+1 for a in range(len(xs))]

def read_sample(folder,n,nx,ny,a,b):
    f=folder/f'r-{a}-{b}.txt';h,*lines=f.read_text().splitlines()
    if tuple(map(int,h.split()))!=(n,nx,a,ny,b):raise ValueError(f'wrong header in {f}')
    rows=[[int(v,16) for v in line.split()] for line in lines]
    if len(rows)!=ny or any(len(row)!=nx or any(not 0<=v<=MASK for v in row) for row in rows):
        raise ValueError(f'bad coefficient rows in {f}')
    return rows

def stages(interpolation,residues):
    acc=[]
    for values,(product,mod,inverse) in zip(residues,interpolation.stages):
        r=rem(acc,mod)
        delta=[(v-u)&MASK for v,u in zip(values,r)]
        stage=rem(mul(delta,inverse),mod)
        lifted=mul(product,stage)
        acc.extend([0]*(len(lifted)-len(acc)))
        acc=[(v+u)&MASK for v,u in zip(acc,lifted)]
        assert rem(acc,mod)==values
        yield stage

def recover(n,folder):
    nx,ny,xs,ys=specs(n);sizes=shape(n)
    blocks=[[] for _ in ys]
    ycrt=Interpolation(ny,ys)
    for a,rows in zip(xs,sizes):
        samples=[read_sample(folder,n,nx,ny,a,b) for b in ys[:rows]]
        table=[[None]*nx for _ in samples]
        for i in range(nx):
            obs=[[s[j][i] for j in range(ny)] for s in samples]
            for stage,s in enumerate(stages(ycrt,obs)):table[stage][i]=s
        for b,s in enumerate(table):blocks[b].append(s)
    dx,dy=n*n-1,(n-1)**2
    reconstruction=[[0]*(len(ys)*ny) for _ in range(dx+1)]
    for b,obs in enumerate(blocks):
        xcrt=Interpolation(nx,xs[:len(obs)])
        product=ycrt.stages[b][0]
        polys=[xcrt.run([[a[i][j] for i in range(nx)] for a in obs]) for j in range(ny)]
        for i,row in enumerate(zip(*polys)):
            if i>dx or max_cycles(dx-i)<ny*b:
                if any(row):raise ValueError('nonzero Newton coefficient outside the isoperimetric support')
                continue
            for j,v in enumerate(mul(product,list(row))):
                reconstruction[i][j]=(reconstruction[i][j]+v)&MASK
    for i,row in enumerate(reconstruction):
        if any(row[max_cycles(dx-i)+1:]):raise ValueError('rank/nullity support check failed')
    rank=[row[:dy+1] for row in reconstruction]
    # Verify the reconstructed polynomial against every supplied bivariate quotient.
    for a,rows in zip(xs,sizes):
        xm=modulus(nx,a)
        at_x=[rem(list(row),xm) for row in zip(*rank)]
        columns=list(zip(*at_x))
        for b in ys[:rows]:
            expected=read_sample(folder,n,nx,ny,a,b)
            actual=list(map(list,zip(*(rem(v,modulus(ny,b)) for v in columns))))
            if actual!=expected:raise ValueError('two-variable quotient check failed')
    tmp=[shift_minus_one(row) for row in rank]
    return rank,list(map(list,zip(*(shift_minus_one(row) for row in zip(*tmp)))))

if __name__=='__main__':
    from pathlib import Path
    import argparse
    from grid_modular_decode import write
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('side',type=int);p.add_argument('folder',type=Path);p.add_argument('csv',type=Path);p.add_argument('--compare',type=Path)
    a=p.parse_args();write(a.side,a.folder,a.csv,a.compare,decoder=recover)
