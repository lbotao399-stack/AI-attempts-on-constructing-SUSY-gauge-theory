from fractions import Fraction as Q
from pathlib import Path
import json
root=Path(__file__).parent
c=json.loads((root/'finite_cutoff_gauge_probes_certificate.json').read_text())
M=[[Q(s)*Q(x) for x in a] for s,a in zip(c['response_row_scales'],c['integer_response_matrix'])]
J=[[Q(x) for x in r] for r in c['inverse_response_matrix']]
E=[i for i,(p,q) in enumerate(c['channels']) if p==q and p[0]==0]
B=[i for i,(p,q) in enumerate(c['channels']) if p==q and p[0]!=0]
P=[[-sum(J[i][j] for i in a)/3 for j in range(20)] for a in (E,B)]
A=[[-sum(m[i] for i in a) for a in (E,B)] for m in M[:20]]
dot=lambda w,v:sum(a*b for a,b in zip(w,v))
assert [[sum(P[k][i]*A[i][j] for i in range(20)) for j in range(2)] for k in range(2)]==[[1,0],[0,1]]
det=A[0][0]*A[1][1]-A[1][0]*A[0][1]
S=[[A[1][1]/det,-A[0][1]/det],[-A[1][0]/det,A[0][0]/det]]
def shortcut(y):return [dot(w,y[:2]) for w in S]
def exact(y):return [dot(w,y) for w in P]
def certify(res_bounds,tolerance,trusted_scope):
 if not trusted_scope or len(res_bounds)!=20:return ("BLOCKED_NATIVE_RESIDUAL_MISSING",None)
 if any(x is None or x<0 for x in res_bounds[2:]):return ("BLOCKED_NATIVE_RESIDUAL_MISSING",None)
 assert res_bounds[:2]==[0,0]
 errs=[dot(list(map(abs,w[2:])),res_bounds[2:]) for w in P]
 return ("ACCEPT_BOUNDED_EXTRACTION_ERROR" if max(errs)<=tolerance else "BLOCKED_ERROR_BUDGET",errs)
bounds=[Q(0),Q(0)]+[Q(1,100)]*18
z=[dot(a,[Q(3),Q(5)]) for a in A]
for coord in range(2):
 r=[Q(0),Q(0)]+[(1 if w>=0 else -1)*Q(1,100) for w in P[coord][2:]]
 y=[a+b for a,b in zip(z,r)]
 assert shortcut(y)==[3,5]
 status,errs=certify(bounds,Q(1,20),True)
 assert status=="ACCEPT_BOUNDED_EXTRACTION_ERROR" and exact(y)[coord]-shortcut(y)[coord]==errs[coord]
assert certify(bounds,Q(1,100),True)[0]=="BLOCKED_ERROR_BUDGET"
assert certify(bounds,Q(1),False)[0]=="BLOCKED_NATIVE_RESIDUAL_MISSING"
structural=[(i,P[0][i]) for i in range(2,20) if P[0][i]]
i,_=max(structural,key=lambda x:abs(x[1]))
adv=z.copy();adv[i]+=Q(1,100)
b=[Q(0)]*20;b[i]=Q(1,100)
status,err=certify(b,Q(1,20),True)
assert shortcut(adv)==[3,5] and abs(exact(adv)[0]-3)==err[0]
l1=[sum(map(abs,w[2:])) for w in P]
assert l1[0]<Q(4635,1000) and l1[1]<Q(4761,1000)
print("restricted residual L1",*[float(x) for x in l1],"sparse adversary row",i,"exact electric error",err[0])
print("known 1/100 residual PASS tol 1/20; tol 1/100 and missing source bounds BLOCKED")
uncentered=[[w-(S[k][i] if i<2 else 0) for i,w in enumerate(P[k])] for k in range(2)]
for k,diff in enumerate(uncentered):
 r=[(1 if w>=0 else -1)*Q(1,100) for w in diff]
 y=[a+b for a,b in zip(z,r)]
 assert exact(y)[k]-shortcut(y)[k]==sum(map(abs,diff))/100
print("uncentered residual amplification",*[float(sum(map(abs,w))) for w in uncentered])
