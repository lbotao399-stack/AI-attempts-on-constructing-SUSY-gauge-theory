"""Integer upper bound on the heavy Wilson patch Rayleigh quotient of a supplied vector."""
from fractions import Fraction
from itertools import product
from math import isqrt

PERM=((0,1,2,3),(3,2,1,0),(3,2,1,0),(2,3,0,1))
PHASE=((0,0,2,2),(1,1,3,3),(0,2,2,0),(1,3,3,1))
SCALE=2**40


def rotation_floor(q):
    ratios=[float(v).as_integer_ratio() for v in q]
    common=max(den for _,den in ratios)
    w,x,y,z=(k*(common//den)*s for (k,den),s in zip(ratios,(1,-1,1,-1)))
    v=(x,y,z)
    norm=w*w+x*x+y*y+z*z
    assert norm
    cross=((0,-z,y),(z,0,-x),(-y,x,0))
    return [[SCALE*((2*w*w-norm)*(i==j)+2*v[i]*v[j]+2*w*cross[i][j])//norm
             for j in range(3)] for i in range(3)]


def quarter(x,y,k):
    return ((x,y),(-y,x),(-x,-y),(y,-x))[k%4]


def enclose(data):
    n=int(data['period']); center=list(map(int,data['center']))
    keys=[tuple(map(int,k)) for k in data['keys']]
    rotations={k:rotation_floor(q) for k,q in zip(keys,data['archive_links'])}
    vr=list(map(int,data['vr'])); vi=list(map(int,data['vi']))
    assert len(vr)==len(vi)==972 and n>=6 and n%2==0
    assert all(0<=i<n and i%2==0 for i in center)
    norm=sum(x*x+y*y for x,y in zip(vr,vi))
    assert norm>0
    acc={}; errors={}
    def row(p):
        return acc.setdefault(p,[0]*24),errors.setdefault(p,[0]*24)
    # Represent 2*D on the grid SCALE^(-1). The center mass term is 7*sqrt(2)/2.
    diagonal=isqrt(98*SCALE*SCALE)//2
    assert 4*diagonal**2<=98*SCALE**2<4*(diagonal+1)**2
    for j,off in enumerate(product(range(-1,2),repeat=4)):
        y=tuple((a+b)%n for a,b in zip(center,off))
        sums,err=row(y)
        for i in range(12):
            for comp,value in enumerate((vr[12*j+i],vi[12*j+i])):
                sums[2*i+comp]+=diagonal*value
                err[2*i+comp]+=abs(value)
        for mu in range(4):
            for sign in (-1,1):
                out=list(y);out[mu]=(out[mu]+sign)%n;out=tuple(out)
                tail=out if sign<0 else y
                mat=rotations[tail+(mu,)]
                seam=-1 if mu==0 and tail[0]==n-1 else 1
                sums,err=row(out)
                for spin in range(4):
                    real=[];imag=[]
                    for colour in range(3):
                        i=12*j+3*spin+colour;h=12*j+3*PERM[mu][spin]+colour
                        x,z=quarter(vr[h],vi[h],PHASE[mu][spin])
                        real.append(vr[i]+sign*x);imag.append(vi[i]+sign*z)
                    for comp,values in enumerate((real,imag)):
                        error=sum(map(abs,values))
                        for a in range(3):
                            k=6*spin+2*a+comp
                            sums[k]-=seam*sum((mat[a][b] if sign<0 else mat[b][a])*values[b] for b in range(3))
                            err[k]+=error
    lower=sum(max(0,abs(s)-e)**2 for p in acc for s,e in zip(acc[p],errors[p]))
    upper=sum((abs(s)+e)**2 for p in acc for s,e in zip(acc[p],errors[p]))
    denominator=4*SCALE**2*norm
    return Fraction(lower,denominator),Fraction(upper,denominator)


if __name__=='__main__':
    import argparse
    import numpy as np
    parser=argparse.ArgumentParser()
    parser.add_argument('patch')
    args=parser.parse_args()
    with np.load(args.patch,allow_pickle=False) as data:
        lo,hi=enclose(data)
    print('Rayleigh interval in millionths:',lo*10**6//1,-((-hi*10**6)//1))
