from fractions import Fraction as F
from math import factorial
import numpy as np
# Machin bounds, exact alternating arctan remainders.
def atan(x,n=40):
    z=sum((-1)**k*x**(2*k+1)/F(2*k+1) for k in range(n))
    e=x**(2*n+1)/F(2*n+1)
    return z,z+e if n%2==0 else z-e
lo5,hi5=atan(F(1,5)); lo239,hi239=atan(F(1,239))
pi0,pi1=16*lo5-4*hi239,16*hi5-4*lo239
assert pi0<pi1 and pi1-pi0<F(1,10**50)
def trig(a,odd):
    a=F(a); assert abs(a)<=2
    x=a*pi0
    n=40
    s=sum((-1)**k*x**(2*k+odd)/factorial(2*k+odd) for k in range(n))
    e=abs(x)**(2*n+odd)/factorial(2*n+odd)+abs(a)*(pi1-pi0)
    # Degree <=79 cosine/sine truncated Taylor point; alternating decreasing tail.
    y=float(s)
    assert abs(F.from_float(y)-s)+e<F(1,10**15)
    return y
N=36
axes=[list(F(2*j+1,N) for j in range(N//2))]+[list(F(2*j,N) for j in range(1+N//2))]*3
wt=[[2]*(N//2)]+[[1]+[2]*(N//2-1)+[1]]*3
def grids(fn):
    return np.meshgrid(*(np.array([fn(x,i) for x in a]) for i,a in enumerate(axes)),indexing="ij",sparse=True)
cs=grids(lambda p,i:trig(p,0)); sn=grids(lambda p,i:trig(p,1))
wg=np.meshgrid(*(np.array(w,dtype=np.int64) for w in wt),indexing="ij",sparse=True)
weight=wg[0]*wg[1]*wg[2]*wg[3]
assert weight.sum()==N**4
D=4-cs[0]-cs[1]-cs[2]-cs[3]
d=D*D+sn[0]**2+sn[1]**2+sn[2]**2+sn[3]**2
for dt in (0,1):
    for sp in ((0,0,0),(2,0,0),(1,1,0)):
        delta=(dt,)+sp
        c=grids(lambda p,i:trig(p*delta[i],0)); s=grids(lambda p,i:trig(p*delta[i],1))
        zz=[np.sum(weight*D*c[0]*c[1]*c[2]*c[3]/d)/N**4]
        for i in range(4):
            z=weight*sn[i]*s[i]
            for j in range(4):
                if i!=j:z=z*c[j]
            zz.append(np.sum(z/d)/N**4)
        print(delta,' '.join(f'[{x-1e-6:.9f},{x+1e-6:.9f}]' if x else '[0,0]' for x in zz))
