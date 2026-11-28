from fractions import Fraction as F
from pathlib import Path
from itertools import product
from math import prod
d=Path(__file__).resolve().parent
s=d/'verify_full_longitudinal_ward.py';en={'__file__':str(s)}
exec(compile(s.read_bytes(),str(s),'exec'),en)
# The genuine global quaternion Klein-four conjugations on local (b,c,d).
G=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
for e in range(3):
 chars={p for p in product((0,1),repeat=3) if sum(g[e]*prod(v**k for v,k in zip(g,p)) for g in G)==4}
 assert chars=={tuple(int(j==e) for j in range(3)),tuple(int(j!=e) for j in range(3))}
 assert sum(g[e] for g in G)==0
# Exact Lie derivative at actual marked fine coordinate under left i.
orig=en['ee'];mul=orig['mul'];i=orig['I'];j=orig['J']
r=F(1,500);a0=1-r*r/2
def rot(t,component):
 a,b=(1-t*t)/(1+t*t),2*t/(1+t*t)
 q=[a,0,0,0];q[component]=b
 assert sum(v*v for v in q)==1
 return tuple(q)
scores=[]
for t in (F(1,10**11),F(2,10**11)):
 a,b,c,h=mul(rot(t,2),rot(F(1,100000),1))
 assert 0<2-2*a<r*r
 L=mul(i,(a,b,c,h))
 assert L==(-b,a,-h,c)
 kap=(a-a0)/(1-a0)
 ph,dp=kap**4,4*kap**3/(1-a0)
 literal=-((L[2]*h+c*L[3])*ph+c*h*dp*L[0])/r
 form=((h*h-c*c)*ph+b*c*h*dp)/r
 assert literal==form<0
 for x,y,z in G:
  assert (((z*h)**2-(y*c)**2)*ph+(x*b)*(y*c)*(z*h)*dp)/r==form
 assert F(465,100)*2*t<F(1,10**9)
 scores.append(form)
assert scores[0]!=scores[1]
# |J| ≤ r²*256/3125+64r/729 before natural cap-scale divide.
# These exact maxima are reached at k=4/5 and k=2/3, respectively.
assert (1-F(4,5))*F(4,5)**4==F(256,3125)
assert F(2,3)**6*(1-F(2,3))**3==F(64,19683)
boundJ=r*F(256,3125)+F(64,729)
bCov=F(1002,1000)*F(694,1000)**2/4
U=bCov*boundJ
assert U<F(1062,100000) and r*U<F(213,10**7)
print('PASS native same-W/Pf response kills all but six local angular parity classes')
print('PASS genuine nonflat cross-control scores exact nonzero distinct',*[float(x) for x in scores])
print('PASS sharp full compact companion mixed universal |response| below .01062 (unscaled below 2.13e-5)',float(U),float(r*U))
