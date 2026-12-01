"""Exact Hopf phase reduction and two-link coupling witness, not a Haar integral."""
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from itertools import combinations
import io
import numpy as np
from scipy.linalg import expm
with redirect_stdout(io.StringIO()):
    mod=run_path(str(Path(__file__).with_name("e07_stage30_pointwise.py")))
run=mod["run"]
run.__globals__["m"]=-1/2592
run.__globals__["coupling"]=1.
sites,step,gen=mod["sites"],mod["step"],mod["gen"]
x,y=(0,)*4,(1,)*4
e=((0,0,1,1),2); f=((0,0,1,2),2)
marks={(step(x,2,1),1),(step(y,2,1),1)}
U0={(p,j):expm(.012*gen[2]) if (p,j) in marks else np.eye(2) for p in sites for j in range(4)}

def loops(p,i,j):
    q=step(p,i,1); r=step(p,j,1)
    return ((p,i,1),(q,j,1),(r,i,-1),(p,j,-1))
plaquettes=[loops(p,i,j) for p in sites for i,j in combinations(range(4),2)]
common=[[a[:2] for a in P] for P in plaquettes if {e,f}<={a[:2] for a in P}]
assert len(common)==1 and not set(common[0])&marks
for point in (x,y):
    for a,b in combinations(range(4),2):
        path=((a,1),(b,1),(a,-1),(b,-1))
        for i in range(4):
            p=point
            for j,s in path[i:]+path[:i]:
                q=step(p,j,s)
                assert (p if s==1 else q,j) not in (e,f)
                p=q
def SW(U):
    def value(P):
        M=np.eye(2)
        for p,d,s in P:
            V=U[p,d]; M=M@(V if s==1 else V.conj().T)
        return 2*(2-np.trace(M).real)
    return sum(value(P) for P in plaquettes)
def test(U):
    assert max(np.linalg.norm(A-np.eye(2),2) for A in U.values())<.01
    F,B,logPF,_=run(U)
    return SW(U),logPF,F[2],B[2]
def hopf(r,phi,psi):
    a=np.sqrt(1-r*r)*np.exp(1j*phi)
    b=r*np.exp(1j*psi)
    return np.array([[a,b],[-b.conjugate(),a.conjugate()]])
def pair(shift):
    U=U0.copy()
    U[e]=hopf(.003,.002,.4+shift)
    U[f]=hopf(.004,-.003,-.6+shift)
    return test(U)
A,B=pair(0),pair(.83)
print("common transverse phase shift; action/logPf/F/B errors",
      abs(A[0]-B[0]),abs(A[1]-B[1]),np.linalg.norm(A[2]-B[2]),np.linalg.norm(A[3]-B[3]))
assert max(np.linalg.norm(x-y) for x,y in zip(A,B))<2e-12
s,t=.006,.010
def diag(a,b):
    U=U0.copy()
    U[e]=expm(a*gen[2])
    U[f]=expm(b*gen[2])
    return test(U)
d00,d10,d01,d11=diag(0,0),diag(s,0),diag(0,t),diag(s,t)
assert max(np.linalg.norm(T[2]-d00[2]) for T in [d10,d01,d11])<1e-15
ds=d11[0]+d00[0]-d10[0]-d01[0]
pred=4*(np.cos(s/2)+np.cos(t/2)-np.cos((s-t)/2)-1)
dpf=d11[1]+d00[1]-d10[1]-d01[1]
dw=dpf-ds
assert abs(ds-pred)<2e-13 and abs(dw)>1e-7
print("commuting longitudinal mixed S_W, predicted, log Pf, log physical weight",
      ds,pred,dpf,dw)
from fractions import Fraction as F
# Dominance at g=.2: cos((s-t)/2) >= 1-(.01)^2/2 on the rectangle.
lower=25*(1-F(1,20000))-4*F(100,47)**2
assert lower>F(68,10)
dominance=dpf-25*ds
assert dominance>float(lower)*s*t
print("g=0.2 mixed log weight discrete increment",dominance,"rigorous monotone lower",float(lower)*s*t)
