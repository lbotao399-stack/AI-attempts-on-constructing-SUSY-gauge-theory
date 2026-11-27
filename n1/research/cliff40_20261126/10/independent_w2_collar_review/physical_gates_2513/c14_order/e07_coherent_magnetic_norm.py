from fractions import Fraction as Q
from collections import Counter
import json
from pathlib import Path
rows=json.loads(Path('e07_whole_order.json').read_text())
d=Counter()
for v in rows:
 if v['kind']=='MAG_SINGLE_SLICE':
  d[(v['F_time'],tuple(v['plane']),v['leaf'])]+=v['formula_sign']
assert len(d)==36 and all((v=={2:1,3:0,4:-1}[k[0]]) for k,v in d.items())
assert sum(v==0 for v in d.values())==12
# Native Clifford bivectors: on each chirality the three axes are i times Pauli, with signs.
P=[[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]]
def m(A,B):return [[sum(a*b for a,b in zip(r,c))for c in zip(*B)]for r in A]
for i in range(3):
 for j in range(3):
  a,b=m(P[i],P[j]),m(P[j],P[i])
  assert all(a[k][h]+b[k][h]==2*int(k==h and i==j)for k in range(2)for h in range(2))
q=lambda z:-z**4+9*z*z-12
x,y=Q('2.715'),Q('2.716')
assert q(x)>0>q(y)
upper=(y*y-4)/(x**3-3*x)
assert upper<Q(2,7)
local=(8**2*7)*12
assert Q(local,7)==768
print('true same-slice rotation rows: 12 middle cancellations; surviving 12 per t2,t4')
print('native Pauli vector row identity: no cross-plane squared-norm terms')
print('positive same-AP commutator ratio spectral upper',float(upper),' < 2/7; normalized magnetic HS² upper',768)
