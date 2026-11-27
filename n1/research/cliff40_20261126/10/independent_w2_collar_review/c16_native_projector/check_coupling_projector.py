from fractions import Fraction as Q
from pathlib import Path
import json
p=Path(__file__).with_name("finite_cutoff_gauge_probes_certificate.json")
c=json.loads(p.read_text()); n=len(c["channels"]); assert n==21
def mv(M,x):return [sum(a*b for a,b in zip(row,x)) for row in M]
M=[[Q(x)*Q(s) for x in row] for row,s in zip(c["integer_response_matrix"],c["response_row_scales"])]
B=[[Q(x) for x in row] for row in c["inverse_response_matrix"]]
E=[i for i,(a,b) in enumerate(c["channels"]) if a==b and a[0]==0]
H=[i for i,(a,b) in enumerate(c["channels"]) if a==b and a[0]!=0]
assert len(E)==len(H)==3
pE=[-sum(B[i][j] for i in E)/3 for j in range(n)]
pH=[-sum(B[i][j] for i in H)/3 for j in range(n)]
assert pE[-1]==pH[-1]==0
def eval_coeff(v):
 assert len(v)==n and len(set(x["probe"] for x in v))==n
 assert len({x["step"] for x in v})==len({x["law"] for x in v})==1
 assert [x["order"] for x in v]==[2]*20+[4]
 s=[Q(x["coefficient"]) for x in v]
 return tuple(sum(w*y for w,y in zip(b,s)) for b in (pE,pH))
v=[Q(0)]*n
for i in E:v[i]=-3
for i in H:v[i]=-5
for i,t in ((5,1),(9,-1),(12,1)):v[i]=Q(7*t,2)
y=mv(M,v)
assert mv(B,y)==v
rows=[dict(probe=i,step="calibration-only",law="saved-native-geometric-matrix",order=(2 if i<20 else 4),coefficient=str(x)) for i,x in enumerate(y)]
assert eval_coeff(rows)==(Q(3),Q(5))
rows[-1]["law"]="continuum"
try:eval_coeff(rows)
except AssertionError:pass
else:raise AssertionError("foreign law accepted")
print("Exact inverse beta_E beta_B 3 5; theta calibration recovered; fourth row contributes zero to both diagonal projections")
print("absolute L1 response factors",float(sum(map(abs,pE))),float(sum(map(abs,pH))))
