"""Native 48->16 two-site local center subgroup, integrated before log."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
import json
import native48_pilot as N
def I(x):x=Q(x);return x,x
def add(*a):return sum(x[0] for x in a),sum(x[1] for x in a)
def mul(*a):
 from math import prod
 x=[prod(v) for v in product(*a)]
 return min(x),max(x)
def sc(a,k):return mul(a,I(k))
def inv(a):assert a[0]>0;return 1/a[1],1/a[0]
def expneg(x):
 # Invert positive Taylor, geometric remainder (x≤20).
 assert 0<=x<=20
 a=sum((x**j/factorial(j) for j in range(81)),Q())
 e=x**81/factorial(81)/(1-x/82)
 return 1/(a+e),1/a
def tanhb(k0,k1,h):
 e=(expneg(2*h*k1)[0],expneg(2*h*k0)[1])
 return ((1-e[1])/(1+e[1]),(1-e[0])/(1+e[0]))
def tanhder(m,h):
 return sc((1-m[1]**2,1-m[0]**2),h)
def extract(delta):
 frames=[N.shift((4,3,5,5),0,delta),N.shift((5,4,5,4),0,delta)]
 dct=dict(zip(frames,[N.g,N.h]))
 def q(e,s):
  x,d=e[:4],e[4];y=tuple(v%N.C for v in N.shift(x,d,1))
  z=N.mul(dct.get(x,N.one),N.star(dct.get(y,N.one)))
  b=(s[frames.index(x)] if x in frames else 1)*(s[frames.index(y)] if y in frames else 1)
  return tuple(v*b for v in z)
 stars=[{x+(d,) for d in range(4)}|{tuple(v%N.C for v in N.shift(x,d,-1))+(d,) for d in range(4)} for x in frames]
 assert not stars[0]&stars[1]
 def vals(s):
  p={e:q(e,s) for e in N.E}
  a=[]; b=[]
  for r in N.R:
   a.append(sum(v*v*p[e][0] for e,v in r.items()))
   b.append(sum(sum(v*p[e][j] for e,v in r.items())**2 for j in (1,2,3)))
  S=4*N.C**4-16+sum(q(e,s)[0] for r in stars for e in r)
  return sum(x*y for x,y in zip(N.w,a)),sum(x*y for x,y in zip(N.w,b)),S
 data={s:vals(s) for s in product((-1,1),repeat=2)}
 coef=[{p:sum(v[j]*s[0]**p[0]*s[1]**p[1] for s,v in data.items())/4
             for p in product((0,1),repeat=2)} for j in range(3)]
 A,B,S=coef
 assert A[1,1]==B[1,0]==B[0,1]==S[1,1]==0
 assert S[1,0]==8*N.g[0] and S[0,1]==8*N.h[0]
 # Average exactly over source IDs represented by each local center transformation before taking log.
 def box(l,r):
  k=(l,r)
  h1,h2=S[1,0],S[0,1]
  u,v=tanhb(l,r,h1),tanhb(l,r,h2)
  up,vp=tanhder(u,h1),tanhder(v,h2)
  a=add(I(A[0,0]),sc(u,A[1,0]),sc(v,A[0,1]))
  b=add(I(B[0,0]),sc(mul(u,v),B[1,1]))
  ap=add(sc(up,A[1,0]),sc(vp,A[0,1]))
  bp=sc(add(mul(up,v),mul(u,vp)),B[1,1])
  return add(sc(mul(k,add(a,mul(k,ap))),Q(1,8)),sc(mul(k,k,b),-Q(1,12)),
             sc(mul(k,k,k,bp),-Q(1,24)))
 cells=[box(1+Q(j,128),1+Q(j+1,128)) for j in range(128)]
 return dict(shift=delta,raw_branch_points={str(s):list(map(str,v)) for s,v in data.items()},
             Walsh_A={str(p):str(v) for p,v in A.items()},Walsh_B={str(p):str(v) for p,v in B.items()},
             slope_box=out((min(x[0] for x in cells),max(x[1] for x in cells))),beta_noise_k='1..2')
def out(a):
 d=10**10
 return list(map(str,[Q((a[0]*d).__floor__(),d),Q((a[1]*d).__ceil__(),d)]))
x,y=extract(0),extract(2)
assert Q(x['slope_box'][0])>0 and Q(y['slope_box'][1])<0
print(json.dumps(dict(controls=[x,y],full_local_center_orbit='NOT_EVALUATED',
 scope='true native 48→16 two-site center subgroup × global conjugation; terminal posterior, not full Haar'),indent=2))
