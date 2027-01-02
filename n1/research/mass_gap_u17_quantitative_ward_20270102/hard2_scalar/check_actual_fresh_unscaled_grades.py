from fractions import Fraction as Q
import random
import mpmath as mp
r=random.Random(1006)
def zeros(n):return [[Q(0) for j in range(n)] for i in range(n)]
def eye(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def mul(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def add(a,b):return [[x+y for x,y in zip(row,col)] for row,col in zip(a,b)]
def neg(a):return [[-x for x in row] for row in a]
def inv(a):
  n=len(a);t=[list(row)+e for row,e in zip(a,eye(n))]
  for j in range(n):
    k=next(k for k in range(j,n) if t[k][j]);t[j],t[k]=t[k],t[j]
    d=t[j][j];t[j]=[x/d for x in t[j]]
    for i in range(n):
      if i!=j:
        d=t[i][j];t[i]=[x-d*y for x,y in zip(t[i],t[j])]
  return [row[n:] for row in t]
def kron(a,b):
  return [[a[i//len(b)][j//len(b)]*b[i%len(b)][j%len(b)] for j in range(len(a)*len(b))] for i in range(len(a)*len(b))]
for _ in range(100):
  a=Q(r.randrange(-4,5),7);u=Q(r.randrange(1,7),6)
  G0=kron([[3+u,a],[a,4+u]],eye(3))
  S=[[0,Q(1)],[-Q(1),0]]
  X=[[0,Q(2),Q(1)],[-Q(2),0,Q(3)],[-Q(1),-Q(3),0]]
  H1=kron(S,X)
  H2=[[Q(r.randrange(-4,5),10) for j in range(6)] for i in range(6)]
  H2=add(H2,list(map(list,zip(*H2))))
  R0=inv(G0)
  R1=neg(mul(mul(R0,H1),R0))
  R2=neg(mul(R0,add(mul(H1,R1),mul(H2,R0))))
  direct=add(mul(mul(mul(mul(R0,H1),R0),H1),R0),neg(mul(mul(R0,H2),R0)))
  assert R2==direct
  assert sum(R1[c][c] for c in range(3))==0
  assert add(mul(G0,R2),add(mul(H1,R1),mul(H2,R0)))==zeros(6)
mp.mp.dps=70
for _ in range(100):
  rad=mp.mpf(r.randrange(1,200))/1000
  s=mp.mpf('1e-12'); x=s*rad
  F=-2*mp.log(mp.sin(x)/x)
  assert abs(F/s**2-rad**2/3)<mp.mpf('1e-26')
  assert abs(-2*mp.log(mp.sin(x)/x)+2*mp.log(mp.sin(-x)/(-x)))<mp.mpf('1e-60')
for _ in range(500):
  # exact curvature-product flat degree, repeated/coincident leaves allowed
  d=r.choice([2,3,4]);poly=[Q(1)]
  for j in range(d):
    leaf=[Q(0)]+[Q(r.randrange(-5,6),7) for k in range(3)]
    out=[Q(0)]*(len(poly)+len(leaf)-1)
    for i,x in enumerate(poly):
      for k,y in enumerate(leaf):out[i+k]+=x*y
    poly=out
  assert poly[:d]==[0]*d
print("PASS 100 exact 6x6 rooted determinant resolvent jets, 100 analytic Haar jets, 500 curvature product degrees")
