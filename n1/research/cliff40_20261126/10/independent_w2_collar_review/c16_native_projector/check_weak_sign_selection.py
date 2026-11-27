from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
R=Path(__file__).parent
C=json.loads((R/'finite_cutoff_gauge_probes_certificate.json').read_text())
J=[[Q(x) for x in row] for row in C['inverse_response_matrix']]
groups=[[i for i,(p,q) in enumerate(C['channels']) if p==q and (p[0]==0)==b] for b in (True,False)]
P=[[-sum(J[i][j] for i in g)/3 for j in range(20)] for g in groups]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
weights=[Q(65,128),Q(63,128)]
s=[Q(1),Q(-1)]
# Smooth two-probe nonzero fixture plus anti-correlated signed histories.
a=[[Q(1),Q(1,4)]+[Q(0)]*18,[Q(-1,2),Q(1,2)]+[Q(0)]*18]
b=[[Q(1,5),Q(-1,3)]+[Q(0)]*18,[Q(-1,4),Q(1,5)]+[Q(0)]*18]
f=[[s[j]*a[j][i] for i in range(20)] for j in range(2)]
g=[[s[j]*(b[j][i]+a[j][i]**2) for i in range(20)] for j in range(2)]
d=dot(weights,s);assert d==Q(1,64)
F=[dot(weights,[row[i] for row in f]) for i in range(20)]
G=[dot(weights,[row[i] for row in g]) for i in range(20)]
Y=[-(d*z-x*x)/(2*d*d) for x,z in zip(F,G)]
def K(j,k,p):
 return (s[j]*dot(p,g[k])+s[k]*dot(p,g[j]))/2 - dot(p,[x*y for x,y in zip(f[j],f[k])])
samples=[(weights[j]*weights[k],tuple(K(j,k,p) for p in P)) for j,k in product(range(2),repeat=2)]
means=[sum(q*x[i] for q,x in samples) for i in range(2)]
assert [-x/(2*d*d) for x in means]==[dot(p,Y) for p in P]
cov=[[sum(q*(x[i]-means[i])*(x[j]-means[j]) for q,x in samples) for j in range(2)] for i in range(2)]
assert cov[0][0]*cov[1][1]>=cov[0][1]**2
def acceptance(dh,ed,kh,ek,tol):
 dl=abs(dh)-ed;du=abs(dh)+ed
 if dl<=0:return ("BLOCKED_SIGN_INTERVAL",None)
 corners=[-x/(2*q*q) for x,q in product((kh-ek,kh+ek),(dl,du))]
 error=max(abs(x+kh/(2*dh*dh)) for x in corners)
 return ("ACCEPT_BOUNDED_RATIO" if error<=tol else "BLOCKED_ERROR_BUDGET",error)
assert acceptance(d,Q(1,64),means[0],Q(0),Q(1))[0]=="BLOCKED_SIGN_INTERVAL"
assert acceptance(d,Q(1,128),means[0],Q(0),Q(1))[0]=="BLOCKED_ERROR_BUDGET"
assert acceptance(d,Q(0),means[0],Q(1,8192),Q(1,4))==("ACCEPT_BOUNDED_RATIO",Q(1,4))
print('D=',d,'d0-amplification=',1/(2*d*d),'K covariance=', [[round(float(x),6) for x in r] for r in cov])
print('cross 20 vs 2 exact; accept exact D with K radius 1/8192; weak sign blocks other controls')
