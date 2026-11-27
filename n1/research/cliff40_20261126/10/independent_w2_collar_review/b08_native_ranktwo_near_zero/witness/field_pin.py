"""Exact rational SU2 N2 fixture; repeat q(x mod 2, mu) to get physical N6."""
from fractions import Fraction as Q
from itertools import product
import json,hashlib
def mul(a,b):
 w,x,y,z=a;W,X,Y,Z=b
 return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y+y*W+z*X-x*Z,w*Z+z*W+x*Y-y*X)
eta=Q(1,2**40)
base={}
for x,c in enumerate(product(range(2),repeat=4)):
 for mu in range(4):
  t=Q(((x+11)*(mu+6)+3*(x^(mu+1))+3*x*x+7*mu)%17-8,7)
  u,v=(1-t*t)/(1+t*t),2*t/(1+t*t)
  base[x,mu]=(0,u,v,0) if mu==0 and c[0]==1 else (u,0,0,v)
def encode(x):return {str(k):list(map(str,a)) for k,a in x.items()}
assert hashlib.sha256(json.dumps(encode(base),sort_keys=True).encode()).hexdigest()=="97cfadb3465e60b4f51cf4e91f440904a9eb8fe2c6b2be8243bde2867c47f0f8"
a=eta/4; q0=(1-a*a)/(1+a*a); qv=2*a/(1+a*a)
field=base.copy()
field[5,2]=mul((q0,qv,0,0),base[5,2])
field[8,2]=mul((q0,0,-qv,0),base[8,2])
assert all(sum(z*z for z in v)==1 for v in field.values()) and all(sum(z*z for z in v)==1 for v in base.values())
print(json.dumps(dict(epsilon=str(eta),indexed_base=encode(base),indexed_perturbed=encode(field),
 scaleup="At N6 use the exact period-2 repeat of each SU2 link, native AP seam at x0=5 only.",
 warnings="Physical rational field, not a sampled draw; use proof for stated vacuum rank only."),indent=2,sort_keys=True))

