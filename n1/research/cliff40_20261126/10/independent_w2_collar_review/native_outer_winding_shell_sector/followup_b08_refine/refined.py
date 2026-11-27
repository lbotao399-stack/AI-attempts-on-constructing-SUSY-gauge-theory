from fractions import Fraction as F
from math import factorial
from functools import lru_cache
from face import source,arms,deck,gp,link,zero,REVERSE
from math import sqrt
from os import environ
from scipy.linalg import lu_factor,lu_solve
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
mass=F(environ.get("B08_M","0"))
assert abs(mass)<=F(1,20155392)
D=(4+float(mass))-cs[0]-cs[1]-cs[2]-cs[3]
d=D*D+sn[0]**2+sn[1]**2+sn[2]**2+sn[3]**2

def psum(z):
    v=np.ravel(z)
    while len(v)>1:
        if len(v)%2:v=np.concatenate([v,[0.]])
        v=v[::2]+v[1::2]
    return v[0]
@lru_cache(None)
def kernel(delta):
    c=grids(lambda p,i:trig(p*delta[i],0)); ss=grids(lambda p,i:trig(p*delta[i],1))
    cc=[psum(weight*D*c[0]*c[1]*c[2]*c[3]/d)/N**4]
    for i in range(4):
        z=weight*sn[i]*ss[i]
        for j in range(4):
            if i!=j:z=z*c[j]
        cc.append(psum(z/d)/N**4)
    return cc
lo=d-5e-13
assert np.min(lo)>1/325 and psum(weight/(lo*lo))/N**4<.9
eps=F(1,10**9)+F(1,20155392)/(1-F(18,20155392))
from iv import I
from face import reset
@lru_cache(None)
def kd(delta):
    c=grids(lambda p,i:trig(p*delta[i],0)); ss=grids(lambda p,i:trig(p*delta[i],1))
    cc=[psum(weight*(d-2*D*D)*c[0]*c[1]*c[2]*c[3]/d**2)/N**4]
    for i in range(4):
        z=weight*sn[i]*ss[i]
        for j in range(4):
            if i!=j:z=z*c[j]
        cc.append(psum(-2*D*z/d**2)/N**4)
    return cc

eta=F(1,20155392)
@lru_cache(None)
def kbox(dx):
    x=kernel(dx); d=kd(dx)
    return [(F.from_float(float(v)),F(1,10**9)+eta*(abs(F.from_float(float(w)))+F(1,10**7))+eta**2*18**3) for v,w in zip(x,d)]
def slot(d,kind,proj):
 total=I(0);src=deck(source,'c')
 for dx,cl in arms[d].items():
  cf=kbox((d,*dx))
  for a,u in deck(cl,kind):
   for b,w in zip((0,1,2,4,8),cf):
    for c,v in src:
     z,k=gp((proj,a,b,c))
     if not z:
      r,ep=w
      total-=4*k*u*v*I(r-ep,r+ep)
 L=2*sum(sum(max(abs(u.a),abs(u.b)) if hasattr(u,'a') else abs(u) for _,u in deck(cl,kind)) for cl in arms[d].values())
 # source clover l1 =1 in this exact frozen configuration
 assert sum(abs(v) for _,v in deck(source,'c'))==F(1,2)
 pad=(F(148,10**11) if REVERSE else F(53,10**11))*L
 return total+I(-pad,pad)
def result(lo,hi):
 reset(lo,hi)
 C=[slot(12,'c',i) for i in (0,1)]
 t=[(slot(13,'tau',i)-slot(11,'tau',i))/2 for i in (0,1)]
 r=[(slot(13,'r',i)-slot(11,'r',i))/2 for i in (0,1)]
 return C+t+r

import json
for j in range(160):
 a=F(39,100)+F(j,16000)
 row=result(a,a+F(1,16000))
 print(j, json.dumps([[str(x.a),str(x.b)] for x in row]))
