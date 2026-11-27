from fractions import Fraction as F
from math import factorial
from functools import lru_cache
from face import source,arms,deck,gp,REVERSE,wilson_price
import numpy as np
# Machin bounds, exact alternating arctan remainders.
def atan(x,n=40):
    z=sum((-1)**k*x**(2*k+1)/F(2*k+1) for k in range(n))
    e=x**(2*n+1)/F(2*n+1)
    return z,z+e if n%2==0 else z-e
lo5,hi5=atan(F(1,5)); lo239,hi239=atan(F(1,239))
pi0,pi1=16*lo5-4*hi239,16*hi5-4*lo239
assert pi0<pi1 and pi1-pi0<F(1,10**50)
old0,old1=pi0,pi1
T=10**30
pi0,pi1=F(int(old0*T),T),F(int(old1*T)+1,T)
assert pi0<old0<old1<pi1
@lru_cache(None)
def trig(a,odd):
    a=(F(a)+1)%2-1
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

def kernel(delta):
    c=grids(lambda p,i:trig(p*delta[i],0)); ss=grids(lambda p,i:trig(p*delta[i],1))
    cc=[np.sum(weight*D*c[0]*c[1]*c[2]*c[3]/d)/N**4]
    for i in range(4):
        z=weight*sn[i]*ss[i]
        for j in range(4):
            if j!=i:z=z*c[j]
        cc.append(np.sum(z/d)/N**4)
    return cc
src=deck(source,'c')
facts={'c':[(12,F(1))],'tau':[(13,F(1,2)),(11,F(-1,2))],'r':[(13,F(1,2)),(11,F(-1,2))]}
lo=d-5e-13
assert np.min(lo)>1/325 and np.sum(weight/(lo*lo))/N**4<.9
# Exact slot enclosure is <=1e-9 after average reciprocal-square bound.
rho=F(1,12*N**4)
err0=F(1,10**9)
err_m=rho/(1-18*rho)
rows={}
for group in ('c','tau','r'):
    mid=[]; rad=[]
    for proj in (0,1):
        agg=F(0); l1=F(0)
        for t,coef in facts[group]:
            for x,q in arms[t].items():
                G=kernel((t,*x))
                for a,u in deck(q,group):
                    for b,gv in zip((0,1,2,4,8),G):
                        for c,v in src:
                            z,k=gp((proj,a,b,c))
                            if z==0:
                                l1+=abs(coef*4*u*v)
                                agg-=coef*4*k*u*v*F.from_float(float(gv))
        e=l1*(err0+err_m)
        mid.append(agg); rad.append(e)
    print(group, [(float(a-r),float(a+r),str(r)) for a,r in zip(mid,rad)])
    rows[group]=[(a-r,a+r) for a,r in zip(mid,rad)]



def mulbox(a,b):
    v=[x*y for x in a for y in b]; return min(v),max(v)
def subbox(a,b):return a[0]-b[1],a[1]-b[0]
ci,cg=rows['c']; ti,tg=rows['tau']; ri,rg=rows['r']
d0=subbox(mulbox(ci,tg),mulbox(cg,ti))
p0=subbox(mulbox(rg,ti),mulbox(ri,tg))


print("all natural masses D",tuple(map(float,d0)),"P",tuple(map(float,p0)))


assert wilson_price()==62
assert rg==(0,0)
if REVERSE:
    assert p0[1]<-F(1,10**10)
else:
    assert p0[0]>F(8,10**11)
gg=F(1,8000)
assert F(2,N*N)-rho>gg
Lscope=4*216*(2*48*12*2/gg+144*32/gg**2)
e=F(3,10**10)
assert Lscope*F(1,10**24)<e
wide=lambda z:(z[0]-e,z[1]+e)
ci,cg,ti,tg,ri,rg=map(wide,(ci,cg,ti,tg,ri,rg))
pp=subbox(mulbox(rg,ti),mulbox(ri,tg))
if REVERSE:
    assert pp[1]<-F(18,10**11)
    assert d0[1]<-F(18,10**8)
else:
    assert pp[0]>F(8,10**11)
    assert d0[0]>F(1,10**7)
print("strict conditioned P with Haar tube",tuple(map(float,pp)))
