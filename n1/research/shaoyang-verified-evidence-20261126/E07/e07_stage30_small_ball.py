"""Deterministic radius constants and two actual Stage30 pointwise checks."""
from fractions import Fraction as F
from itertools import product
from runpy import run_path
from pathlib import Path
from contextlib import redirect_stdout
import io
import numpy as np
from scipy.linalg import expm
M=F(100,47); R=F(1,100); H=48
L=F(26,4)*(24*M*M*F(76,3)+72*M)
CF=2*H*H*R*M+(H*R)**2*8*M*M
CB=2*L*H*R*M+L*H*R*R*8*M*M
assert F(sum(sum(x)**2 for x in product(range(3),repeat=4)),81)==F(56,3)
assert F(13,3)**2>F(56,3)
# asin(.03)<.031 via sin x ≥ x−x³/6, then cos is 1-Lipschitz.
assert F(31,1000)-F(31,1000)**3/6>F(3,100)
assert F(1,2)-F(62,3000)-F(1,2592)>F(47,100)
assert CF<107 and CB<41860 and L<18887
assert 4*972*M<8273
print("rational bounds CF Lipschitz, CB(g=1) Lipschitz, ell slope",float(CF),float(CB),float(L))
with redirect_stdout(io.StringIO()):
    mod=run_path(str(Path(__file__).with_name("e07_stage30_pointwise.py")))
run=mod["run"]; sites,gen=mod["sites"],mod["gen"]
run.__globals__["m"]=-1/2592
rng=np.random.default_rng(75201)
def V(c):
    return expm(np.einsum("a,aij->ij",c,gen))
def kick(s):
    d=rng.normal(size=3)
    return s*d/np.linalg.norm(d)
edges=[(x,j) for x in sites for j in range(4)]
U={e:V(kick(.015)) for e in edges}
W={e:V(kick(.0001))@U[e] for e in edges}
d=max(np.linalg.norm(U[e]-W[e],2) for e in edges)
assert max(np.linalg.norm(B[e]-np.eye(2),2) for e in edges for B in (U,W))<=.01
FU,BU,PU,_=run(U)
FW,BW,PW,_=run(W)
gaps=np.array([np.linalg.norm(FU[2]-FW[2],2),
               np.linalg.norm(BU[2]-BW[2],2),abs(PU-PW)])
assert np.all(gaps<=np.array([float(CF),float(CB),8273])*d)
print("pointwise d",d,"observed CF, CB, logPf differences",*gaps)
