"""Positive disk rule found numerically, then verified by an exact rational inverse."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
import numpy as np
from scipy.optimize import linprog
p=Path('fifth-spin2-high95-hiU-pressure.json')
assert sha256(p.read_bytes()).hexdigest()=='1e4ba8a3bbcc8c9b5ca4a6ecba1be2d4c5ea15ca9591c94c4795e95a68bc4bbe'
j=json.loads(p.read_text())
basis=[(i,n-i)for n in (0,2,4,6)for i in range(n+1)]
W=[list(map(F,j['weights'][f'{i},{k}']['interval']))for i,k in basis]
z=np.array([float((a+b)/2)for a,b in W]);target=z/z[0]
for n in (40,80):
 cand=[(F(i,n),F(j,n)) for i in range(n)for j in range(-n+1,n) if i*i+j*j<n*n]
 X=np.array(cand,float).T
 A=np.array([X[0]**i*X[1]**k for i,k in basis])
 ans=linprog(np.zeros(len(cand)),A_eq=A,b_eq=target,bounds=(0,None),method='highs',options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
 if not ans.success:continue
 keep=np.flatnonzero(ans.x>0)
 if len(keep)==16:
  q=[cand[k]for k in keep];break
else:raise RuntimeError('no usable basic point')
M=[[a**i*b**k for a,b in q]+[F(int(l==col))for col in range(16)]for l,(i,k) in enumerate(basis)]
for i in range(16):
 r=next(l for l in range(i,16)if M[l][i]);M[i],M[r]=M[r],M[i]
 t=M[i][i];M[i]=[v/t for v in M[i]]
 for l in range(16):
  if l!=i:
   t=M[l][i];M[l]=[a-t*b for a,b in zip(M[l],M[i])]
rr=[]
for r in M:
 terms=[sorted((a*l,a*h))for a,(l,h) in zip(r[16:],W)]
 rr.append(list(map(sum,zip(*terms))))
assert min(b[0]for b in rr)>0
for i,k in basis:
 terms=[sorted((a**i*b**k*l,a**i*b**k*h))for (a,b),(l,h) in zip(q,rr)]
 lo,hi=map(sum,zip(*terms));p0=W[basis.index((i,k))];assert lo<=p0[0]<=p0[1]<=hi
print(json.dumps(dict(status='EXACT_POSITIVE_CONDITIONAL_W_REMAINDER_CUBATURE_FIXED_QS_ONLY',
 disk_nodes=[list(map(str,z))for z in q],weights=[list(map(str,z))for z in rr],
 weight_min_lower=float(min(z[0]for z in rr)),l1_upper=float(sum(z[1]for z in rr)),condition_estimate=float(np.linalg.cond(A[:,keep])),
 total_actual_native_rows_needed=16*7,no_native_mark_assembled=True)))
