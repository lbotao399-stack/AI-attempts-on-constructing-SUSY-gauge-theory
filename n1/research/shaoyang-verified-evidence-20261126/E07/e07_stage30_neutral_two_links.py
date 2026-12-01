"""Pinned finite fixture: neutral spectator under commuting changes and Hessian trace."""
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from inspect import getsource
from itertools import combinations
import io
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import splu
from scipy.linalg import expm

with redirect_stdout(io.StringIO()):
    mod=run_path(str(Path(__file__).with_name("e07_stage30_pointwise.py")))
env=mod["run"].__globals__.copy()
env["m"]=-1/2592
step,sites,gen,gam,ad,Cifull,N=[env[k] for k in ("step","sites","gen","gam","ad","Cifull","N")]
x,y=(0,)*4,(1,)*4
e=((0,0,1,1),2)
f=((0,0,1,2),0)
marks={(step(x,2,1),1),(step(y,2,1),1)}
U={(q,i):expm(.012*gen[2]) if (q,i) in marks else np.eye(2) for q in sites for i in range(4)}
read=set()
forest=set()
for s in (x,y):
    for i,j in combinations(range(4),2):
        cyc=((i,1),(j,1),(i,-1),(j,-1))
        for k in range(4):
            p=s
            for mu,sg in cyc[k:]+cyc[:k]:
                q=step(p,mu,sg)
                read.add((p if sg==1 else q,mu))
                p=q
for s in sites:
    p=x
    for i,c in enumerate(s):
        for _ in range(c):
            forest.add((p,i));p=step(p,i,1)
for p,mu in (e,f):
    assert (p,mu) not in read|forest and x not in (p,step(p,mu,1))
stash={}
def capture(ld,hx,hy):
    if not stash: stash.update(ld=ld,hx=hx,hy=hy)
src=getsource(mod["run"])
key="hx,hy=clover(x),clover(y)"
assert src.count(key)==1
src=src.replace(key,key+"\n    capture(ld,hx,hy)")
env["capture"]=capture
exec(compile(src,"<local fixture instrumentation>","exec"),env)
run=env["run"]
r0,b0,_,_=run(U)
LD,hx,hy=[stash[k] for k in ("ld","hx","hy")]
selected=np.unravel_index(np.abs(r0[2]).argmax(),r0[2].shape)
for s,t in [(.006,.010),(-.010,.014),(.016,-.013)]:
    V=U.copy(); V[e]=expm(s*gen[2])@U[e]; V[f]=expm(t*gen[2])@U[f]
    assert max(np.linalg.norm(A-np.eye(2),2) for A in V.values())<.01
    r,b,_,_=run(V)
    fe=np.linalg.norm(r[2]-r0[2]); bc=np.linalg.norm(b[2]-b0[2])
    assert fe<1e-15 and bc>1e-13
    print("commuting pair",s,t,"neutral comparator drift",fe,"cubic drift",bc)
def delta(link,a,power):
    z,k=link
    zz=step(z,k,1)
    W=ad(U[link]); S=env["seam"](*link)
    H=env["adgen"][a]
    T=sp.lil_matrix((N,N),dtype=complex)
    i,j=env["cblock"](z),env["cblock"](zz)
    T[i,j]=-np.kron((np.eye(4)-gam[k])/2,S*np.linalg.matrix_power(H,power)@W)
    T[j,i]=-np.kron((np.eye(4)+gam[k])/2,S*W.T@np.linalg.matrix_power(-H,power))
    return T.tocsc()
z=LD.solve(Cifull@hy.T)
D=[delta(e,a,1) for a in range(3)]
Q=[delta(e,a,2) for a in range(3)]
diag=[hx@LD.solve(2*D[i]@LD.solve(D[i]@z)-Q[i]@z) for i in range(3)]
assert np.max(np.abs(diag[0]-diag[1]))<1e-14 and np.max(np.abs(diag[2]))<1e-14
trace=sum(diag)
assert np.linalg.norm(trace)>1e-12
print("Hessian trace norm",np.linalg.norm(trace),"axis-averaged selected coefficient",trace[selected]/6)
def mixed(first,second):
    return hx@LD.solve(first@LD.solve(second@z)+second@LD.solve(first@z))
checker=lambda i,j: mixed(D[i],delta(f,j,1))
maxbad=max(np.linalg.norm(checker(a,b)) for a,b in [(2,0),(2,1),(0,2),(1,2),(2,2)])
assert maxbad<1e-14
print("largest symmetry-forbidden mixed Hessian",maxbad,
      "allowed transverse-transverse mixed norm",max(np.linalg.norm(checker(a,b)) for a in (0,1) for b in (0,1)))
# Validate one actual second derivative against a raw finite difference.
eps=8.e-4
def turn(t):
    V=U.copy(); V[e]=expm(t*gen[0])@U[e]
    return run(V)[0][2]
fd=(turn(eps)-2*r0[2]+turn(-eps))/eps**2
err=np.linalg.norm(fd-diag[0])
assert err<1e-11
print("analytic vs finite-difference transverse Hessian norm error",err)
