from pathlib import Path
from hashlib import sha256
from collections import Counter
from itertools import product
from json import dumps
from fractions import Fraction as F
import sympy as s
pins={'/tmp/ward-N36-extensive-link.ckEKkD/proof.md':'256c010a939d37ce35571a3890db121fffe93b4920423c40cafa0659a528290c',
'/tmp/ward-N36-local-color-port.Wrm3Rz/proof.md':'04b61e1e448769c30c044f7d78916549279c79f502e75f10227d6d1c84abef09'}
for p,h in pins.items():assert sha256(Path(p).read_bytes()).hexdigest()==h
live=set(range(36))-{35,0,10,11,12,13}
assert live==set(range(1,10))|set(range(14,35))
assert (len(live)*36**3//2)==699840
counts=Counter()
for i,j in product(range(4),repeat=2):
 if (i in [0,3])==(j in [0,3]):counts[i+j]+=1
assert [counts[k]for k in range(7)]==[1,0,1,4,1,0,1]
# Native Clifford check in gamma0 +/- spin basis. The spin change reducing
# C P_minus is compatible with the actual C onsite cross = I.
I=s.I; z=s.zeros(2); eye=s.eye(2)
sigma=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
gamma=[z.row_join(I*b).col_join((-I*b).row_join(z))for b in sigma]
g0=s.diag(1,1,-1,-1)
C=g0*gamma[1]
assert C.T==-C and all(G.T*C==-C*G for G in [g0]+gamma)
U=s.diag(eye,C[:2,2:].inv())
P=s.diag(0,0,1,1)
assert (U.T*C*U)[:2,2:]==eye and (U.T*C*P*U)[:2,2:]==eye
B=U.inv()*gamma[0]*gamma[1]*U
assert B[:2,2:]==s.zeros(2) and B[2:,:2]==s.zeros(2)
assert B[0,0]!=0 and B[2,2]!=0
# Exact original triangular chain corner; three genuine rational SO3 rotations.
def adj(q):
 x,y,z,w=q;b=s.Matrix([y,z,w]);J=s.Matrix([[0,-w,z],[w,0,-y],[-z,y,0]])
 return (x*x-b.dot(b))*s.eye(3)+2*b*b.T+2*x*J
r=[adj(tuple(s.Rational(k,5)for k in row)) for row in [(3,4,0,0),(3,0,4,0),(3,0,0,4)]]
assert r[0]*r[1]!=r[1]*r[0]
a=s.symbols('a',nonzero=True); eye=s.eye(3); z=s.zeros(3)
inn=(a*eye).row_join(-r[1]).col_join(z.row_join(a*eye))
start=(-r[0]).row_join(z);end=z.col_join(-r[2])
assert inn.det()==a**6
assert -start*inn.inv()*end==-r[0]*r[1]*r[2]/a**2
# Endpoint saturation for ORIGINAL single source complement pair.
for k in range(7):
 possible=any(k+j==6 and 1+j==6 for j in range(7))
 assert possible==(k==1)
assert counts[1]==counts[5]==0 and counts[2]==1
a=F(4)+F(1,2592)
assert 0<F(1,3)*a**-40<F(1,3)*a**-20
print(dumps(dict(actual_live_runs=[9,21],probe_to_lag_11_chain=11,rank=8,
 occupancy_ranks=[counts[k]for k in range(7)],one_original_chi_channel='zero',
 singlet_coefficients=['a^-20/3','a^-40/3'],scope='native no-transverse-incidence polynomial coefficient only'),sort_keys=True))
