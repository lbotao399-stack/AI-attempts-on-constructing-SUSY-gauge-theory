"""Actual analytic single-link derivative and exact scalar envelope; no Haar integration."""
from pathlib import Path
from contextlib import redirect_stdout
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
env["m"]=-1/2592; env["coupling"]=1.
x,y=(0,)*4,(1,)*4
step,site,gen,gam,ad,Cifull,N=[env[k] for k in ("step","sites","gen","gam","ad","Cifull","N")]
edge=((0,0,1,1),2)
u,v=edge[0],step(*edge,1)
assert x not in (u,v)
e1,e2=env["cblock"](u),env["cblock"](v)
read=set()
from itertools import combinations
for root in [x,y]:
    for i,j in combinations(range(4),2):
        loop=((i,1),(j,1),(i,-1),(j,-1))
        for k in range(4):
            p=root
            for mu,s in loop[k:]+loop[:k]:
                q=step(p,mu,s); read.add((p if s==1 else q,mu)); p=q
forest=set()
for root in site:
    p=x
    for i,j in enumerate(root):
        for _ in range(j): forest.add((p,i)); p=step(p,i,1)
assert edge not in read|forest
marks={(step(x,2,1),1),(step(y,2,1),1)}
U0={(z,k):expm(.012*gen[2]) if (z,k) in marks else np.eye(2) for z in site for k in range(4)}
stash={}
mode=False
def capture(D,L,Q,ld,lL,idx,hx,hy,cubic):
    if not mode:
        stash.update(D=D,L=L,ld=ld,lL=lL,hx=hx,hy=hy,idx=idx,cubic=cubic)
    else: stash["dcubic"]=cubic
def lifted_subset(K): 
    if mode: return stash["dK"]
    return K
src=getsource(mod["run"])
old="Ks=lL.solve(col)[ind,:]"
src=src.replace(old,"Ks=lifted_subset(lL.solve(col)[ind,:])")
src=src.replace("cubic*=coupling**2/4","cubic*=coupling**2/4\n    capture(D,L,Q,ld,lL,ind,hx,hy,cubic)")
assert old not in src
env.update(capture=capture,lifted_subset=lifted_subset)
exec(compile(src,"<pinned independent fixture instrumentation>","exec"),env)
run=env["run"]
I=np.eye(4)
a,b,_,_=run(U0)
idx=np.unravel_index(np.abs(a[2]).argmax(),a[2].shape)
D,L=stash["D"],stash["L"]; LD,LL=stash["ld"],stash["lL"]
h1,h2,ell,ii=[stash[k] for k in ("hx","hy","cubic","idx")]
for i in range(3):
    H=env["adgen"][i]; color=ad(U0[edge])
    Delta=sp.lil_matrix((N,N),dtype=complex)
    Delta[e1,e2]=-np.kron((I-gam[edge[1]])/2,H@color)
    Delta[e2,e1]=np.kron((I+gam[edge[1]])/2,color.T@H)
    Delta=Delta.tocsc()
    z=LL.solve(Cifull[:,ii].toarray())
    stash["dK"]=-LL.solve(Delta@z)[ii,:]
    mode=True
    run(U0)
    mode=False
    z=LD.solve(Cifull@h2.T)
    dz=-LD.solve(Delta@z)
    exact=[h1@dz, stash["dcubic"]@z+ell@dz]
    eps=1e-5
    def near(t):
        V=U0.copy()
        V[edge]=expm(t*gen[i])@V[edge]
        o=run(V)
        return [o[i][2] for i in range(2)]
    pos,neg=near(eps),near(-eps)
    err=max(np.max(np.abs(Du-(P-Q)/(2*eps))) for Du,P,Q in zip(exact,pos,neg))
    assert err<1e-11
    print("unit algebra axis",i,"selected dF",exact[0][idx],"dB",exact[1][idx],"full-tensor FD error",err)
M=F(100,47); H=F(48,100); Lell=F(18887,100)
J2=2*M**3+M**2
F2=H**2*J2
B2=H*(156*J2*M+2*156*M**4+Lell*J2)
# w'/w is bounded by 4*M + 12/g^2 along this relative rotation parametrization.
k=4*M+12
assert F2<6 and B2<9017 and k<21
print("uniform geodesic constants C_F'' C_B'' |log w|' at g=1",float(F2),float(B2),float(k))
