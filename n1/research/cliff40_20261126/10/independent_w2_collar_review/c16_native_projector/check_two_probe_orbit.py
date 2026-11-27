import json
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations
R=Path(__file__).parent
c=json.loads((R/'finite_cutoff_gauge_probes_certificate.json').read_text())
M=[[Q(s)*Q(x) for x in a] for s,a in zip(c['response_row_scales'],c['integer_response_matrix'])]
E=[i for i,(p,q) in enumerate(c['channels']) if p==q and p[0]==0]
B=[i for i,(p,q) in enumerate(c['channels']) if p==q and p[0]!=0]
A=[[-sum(m[i] for i in E),-sum(m[i] for i in B)] for m in M[:20]]
p,q=next((i,j) for i,j in combinations(range(20),2) if A[i][0]*A[j][1]!=A[j][0]*A[i][1])
det=A[p][0]*A[q][1]-A[p][1]*A[q][0]
def extract_audit(y):
 x=(y[p]*A[q][1]-y[q]*A[p][1])/det
 z=(A[p][0]*y[q]-A[q][0]*y[p])/det
 mismatch=[i for i,(a,b) in enumerate(A) if y[i]!=a*x+b*z]
 return x,z,mismatch
y=[3*a+5*b for a,b in A]
assert extract_audit(y)==(3,5,[])
# A shift confined to a third row has same two-probe values but is
# not in the claimed two-dimensional subspace. The full projector detects
# even gauge-coupling contamination where its column is nonzero.
inv=[[Q(x) for x in r] for r in c['inverse_response_matrix']]
PX=[-sum(inv[i][j] for i in E)/3 for j in range(21)]
k=next(i for i in range(20) if i not in (p,q) and PX[i])
z=y.copy();z[k]+=1
assert extract_audit(z)==(3,5,[k])
assert sum(PX[i]*z[i] for i in range(20))!=3
print('rows',p,q,'matrix',A[p],A[q],'det',det,'electric/magnetic 3,5; perturbed row',k,'rejected')
