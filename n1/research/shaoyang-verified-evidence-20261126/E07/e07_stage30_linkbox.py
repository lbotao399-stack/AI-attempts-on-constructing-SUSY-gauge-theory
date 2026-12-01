"""Anisotropic Stage30 single-link exact updates; no gauge integration."""
from contextlib import redirect_stdout
from pathlib import Path
from runpy import run_path
from inspect import getsource
from fractions import Fraction as F
import io
import numpy as np
import scipy.sparse as sp
from scipy.linalg import expm
from scipy.sparse.linalg import splu
p=Path(__file__).with_name("e07_stage30_pointwise.py")
with redirect_stdout(io.StringIO()):
    mod=run_path(str(p))
env=mod["run"].__globals__.copy()
env["m"]=-1/2592
env["coupling"]=1.
N,step,gen,sites=[env[k] for k in ("N","step","gen","sites")]
current=[]
bases=[]
which=None

class LowRank:
    def __init__(self,base,U,V):
        self.base,self.V=base,V
        self.Z=base.solve(U)
        self.small=np.eye(V.shape[0])+V@self.Z
        self.correction=np.linalg.slogdet(self.small)[1]
        self.base_log=np.log(np.abs(base.U.diagonal())).sum()
    def solve(self,b):
        Y=self.base.solve(b)
        return Y-self.Z@np.linalg.solve(self.small,self.V@Y)

def val(f):
    if isinstance(f,LowRank):
        return f.base_log+f.correction
    return np.log(np.abs(f.U.diagonal())).sum()

def make(D,L,Q):
    current[:]=[D,L,Q]
    if which is None:
        return splu(D),splu(L)
    D0,L0,Q0,Dlu,Llu=bases
    x,mu=which; y=step(x,mu,1)
    ii=np.r_[np.arange(env["cblock"](x).start,env["cblock"](x).stop),
             np.arange(env["cblock"](y).start,env["cblock"](y).stop)]
    E=np.zeros((N,len(ii)),complex); E[ii,np.arange(len(ii))]=1
    B=(D-D0)[ii,:][:,ii].toarray()
    R=Q-Q0
    Ud,Vd=E,B@E.conj().T
    if np.linalg.norm(R)>0:
        Ul=np.column_stack([Ud,Q0.conj().T,R.conj().T])
        Vl=np.vstack([Vd,R,Q0+R])
    else:
        Ul,Vl=Ud,Vd
    assert np.linalg.matrix_rank(B,tol=1e-11)<=8
    assert np.max(np.abs((D-D0).toarray()-Ud@Vd))<3e-15
    assert np.max(np.abs((L-L0).toarray()-Ul@Vl))<3e-15
    a,b=LowRank(Dlu,Ud,Vd),LowRank(Llu,Ul,Vl)
    d=dist
    assert abs(.5*a.correction)<=8*(100/47)*d
    print("link",which,"Wilson rank",np.linalg.matrix_rank(B,tol=1e-11),
          "lifted small size",len(b.small),"forest blocks",np.count_nonzero(np.linalg.norm(R.reshape(12,-1,12),axis=(0,2))>1e-14))
    return a,b

src=getsource(mod["run"]).replace("ld,lL=splu(D),splu(L)","ld,lL=make(D,L,Q)")
env.update(make=make,val=val)
assert "ld,lL=make(D,L,Q)" in src
exec(compile(src,"<reuse pinned pointwise scaffold>","exec"),env)
run=env["run"]
I=np.eye(2)
rng=np.random.default_rng(27863)
def mark(t):
    r=rng.normal(size=3)
    return expm(np.einsum("i,ijk->jk",r*t/np.linalg.norm(r),gen))
U={ (x,k):mark(.006) for x in sites for k in range(4)}
run(U)
bases[:]=[*current,splu(current[0]),splu(current[1])]
for edge in [((0,0,0,0),0),((2,0,0,0),0),((1,1,1,1),1)]:
    V=U.copy(); V[edge]=mark(.001)@V[edge]
    dist=np.linalg.norm(V[edge]-U[edge],2)
    exact=run(V)
    which=edge
    updated=run(V)
    which=None
    err=max(abs(exact[2]-updated[2]), max(np.max(np.abs(x-y)) for x,y in zip(exact[0]+exact[1],updated[0]+updated[1])))
    assert err<3e-12
    print("full/refactor vs update max error",err,"distance",dist)
M=F(100,47)
assert 8*M<F(18)
assert 2*M*F(1,50)<1
print("per-link Pf log Lipschitz",float(8*M),"and Wilson action",24)
from collections import Counter
from itertools import combinations
forest=Counter()
read=Counter()
for z in sites:
    x0=(0,)*4
    for mu,count in enumerate(z):
        for _ in range(count):
            forest[x0,mu]+=1
            x0=step(x0,mu,1)
for site in [env["x"],env["y"]]:
    for i,j in combinations(range(4),2):
        loop=((i,1),(j,1),(i,-1),(j,-1))
        for k in range(4):
            v=site
            for mu,s in loop[k:]+loop[:k]:
                w=step(v,mu,s)
                read[v if s==1 else w,mu]+=1
                v=w
far=[(x,mu) for x in sites for mu in range(4) if
     (x,mu) not in read and (x,mu) not in forest and
     env["x"] not in (x,step(x,mu,1))]
assert max(forest.values())==54
M=F(100,47); H=F(48,100)
assert 2*M*M*H*H < F(209,100)
assert F(26,4)*24*M*M*2*M*H+2*M*M*F(18887,100)*H < F(2264)
print("forest links",len(forest),"clover union",len(read),"non-incident far links",len(far))
