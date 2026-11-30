"""Exact controls for local compression and genuine geometric clover/flag fixtures.
The scalar matrices are auxiliary, NOT the physical Hessian."""
from fractions import Fraction as F
from itertools import product
import random
rng=random.Random(143)

def matvec(A,v):
    return [sum(a*b for a,b in zip(row,v)) for row in A]

# Exact powers in a fixed-radius index set, including arbitrary changes outside.
cnt=0
for n in (17,23,31):
  for m in range(1,6):
    for trial in range(7):
      i=rng.randrange(n)
      # R=1 conservative; deliberately nonconstant tridiagonal symmetric entries.
      A=[[F(0) for _ in range(n)] for _ in range(n)]
      for k in range(n):
        A[k][k]=F(rng.randint(-2,2),11)
        l=(k+1)%n
        A[k][l]=A[l][k]=F(rng.randint(-3,3),13)
      dist=lambda j:min((j-i)%n,(i-j)%n)
      I=[j for j in range(n) if dist(j)<=m]
      J=[j for j in range(n) if dist(j)>m]
      B=[row.copy() for row in A]
      for j in J:
        B[j][j]=F(100+rng.randint(0,100))
        k=(j+1)%n
        if k in J: B[j][k]=B[k][j]=F(70)
      v=[F(j==i) for j in range(n)]
      w=[F(j==i) for j in I]
      z=v[:]
      C=[[A[j][k] for k in I] for j in I]
      for _ in range(m):
        v=matvec(A,v); w=matvec(C,w); z=matvec(B,z)
      assert all(v[j]==w[I.index(j)]==z[j] for j in I)
      assert all(v[j]==z[j]==0 for j in J)
      cnt += 1

# Actual four oriented clover paths, exact linear link-vectors (one color).
def clover(mu,nu):
    return [[(mu,1),(nu,1),(mu,-1),(nu,-1)],
            [(nu,1),(mu,-1),(nu,-1),(mu,1)],
            [(mu,-1),(nu,-1),(mu,1),(nu,1)],
            [(nu,-1),(mu,1),(nu,1),(mu,-1)]]
def e(d,s=1): return tuple(s*(j==d) for j in range(4))
def add(x,y): return tuple(a+b for a,b in zip(x,y))
zero=(0,)*4
cl_cnt=0
for mu,nu in product(range(4),repeat=2):
  if mu==nu: continue
  for color in range(3):
    coeff=0
    # Single positive mu-link from y+nu.
    for path in clover(mu,nu):
      x=zero
      for d,s in path:
        y=add(x,e(d,s))
        if d==mu and (x if s==1 else y)==e(nu):
          coeff+=s
        x=y
      assert x==zero
    assert coeff in (-1,1)
    # Any lattice gradient telescopes on the actual oriented paths.
    potential=lambda p: sum((j+1)*(q*q+(color+1)*q) for j,q in enumerate(p))
    for path in clover(mu,nu):
      x=zero; grad=0
      for d,s in path:
        y=add(x,e(d,s)); grad+=potential(x)-potential(y); x=y
      assert grad==0
    cl_cnt+=1

# Exact SU2 quaternion remote-link flag: one link -I, all others identity,
# any incident oriented plaquette has price=2, chord²=4.
def qm(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
I=(1,0,0,0); minus=(-1,0,0,0)
def inv(a): return (a[0],-a[1],-a[2],-a[3])
flags=0
for mu in range(4):
  for nu in range(4):
    if mu==nu: continue
    for s in (1,-1):
      path=[(mu,s),(nu,1),(mu,-s),(nu,-1)]
      x=zero; u=I
      for d,orient in path:
        y=add(x,e(d,orient)); start=x if orient==1 else y
        special=(zero if s==1 else e(mu,-1),mu)
        q=minus if (start,d)==special else I
        u=qm(u,q if orient==1 else inv(q)); x=y
      assert x==zero and 2*(1-u[0])==4
      flags+=1
print("PASS",cnt,"compressed-power remote perturbations;",cl_cnt,"physical linear clover/gradient controls;",flags,"actual SU2 single-link flags")

