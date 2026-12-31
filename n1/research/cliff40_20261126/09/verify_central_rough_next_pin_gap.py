"""Exact algebra/geometry controls, not a discrete replacement of physical Haar."""
from fractions import Fraction as F
from itertools import product, permutations
from math import prod
from collections import Counter
import random

def mat(rows): return tuple(tuple(map(F,r)) for r in rows)
def tr(A): return tuple(zip(*A))
def mm(A,B): return tuple(tuple(sum(x*y for x,y in zip(a,b)) for b in tr(B)) for a in A)
def mv(A,v): return tuple(sum(x*y for x,y in zip(a,v)) for a in A)
def ma(A,B): return tuple(tuple(x+y for x,y in zip(a,b)) for a,b in zip(A,B))
def scale(A,c): return tuple(tuple(c*x for x in a) for a in A)
def eye(): return mat([[int(i==j) for j in range(3)] for i in range(3)])
def sub(v,w): return tuple(x-y for x,y in zip(v,w))
def add(v,w): return tuple(x+y for x,y in zip(v,w))
def norm2(v): return sum(x*x for x in v)
def sc(v,c):return tuple(c*x for x in v)
def det(A):return sum((-1)**sum(i>j for i,j in [(p[0],p[1]),(p[0],p[2]),(p[1],p[2])])*prod(A[i][p[i]] for i in range(3)) for p in permutations(range(3)))
cube=[]
for p in permutations(range(3)):
  for s in product((-1,1),repeat=3):
    A=mat([[s[i] if j==p[i] else 0 for j in range(3)] for i in range(3)])
    if det(A)==1:cube.append(A)
assert len(cube)==24

def quatmul(a,b):
    t,x,y,z=a; u,i,j,k=b
    return(t*u-x*i-y*j-z*k,t*i+x*u+y*k-z*j,t*j-x*k+y*u+z*i,t*k+x*j-y*i+z*u)
def qi(q):return q[:1]+tuple(-x for x in q[1:])
def qpow(q,n):
    a=(F(1),F(0),F(0),F(0))
    for _ in range(n):a=quatmul(a,q)
    return a
def ad(q,v):return quatmul(quatmul(q,(F(0),)+tuple(v)),qi(q))[1:]
def qad(q):return tr(tuple(ad(q,tuple(F(i==j) for i in range(3))) for j in range(3)))

z=mat([[0]*3 for _ in range(3)])
qs=[tuple(map(F,q)) for q in [(1,0,0,0),(0,1,0,0),(F(3,5),F(4,5),0,0),(F(1,2),F(1,2),F(1,2),F(1,2)),(F(5,13),0,F(12,13),0)]]
vs=[(F(1),F(2),F(3)),(F(-3),F(2),F(1)),(F(-1),F(-2),F(-3))]
nrot=0
for q in qs:
    R=qad(q); r=sum(R[i][i] for i in range(3))/3
    avg=z
    for g in cube:avg=ma(avg,mm(mm(g,R),tr(g)))
    avg=scale(avg,F(1,24))
    assert avg==scale(eye(),r)
    assert F(-1,3)<=r<=1
    for x,y,ss in product(vs,vs,(-1,1)):
      y=sc(y,ss)
      value=sum(norm2(sub(x,mv(mm(mm(g,R),tr(g)),y))) for g in cube)/24
      assert value==(1+r)/2*norm2(sub(x,y))+(1-r)/2*norm2(add(x,y))
      assert value>=norm2(sub(x,y))/3
      nrot+=1
# sharp r=-1/3, y=-x
R=qad(qs[1]);x=vs[0];y=sc(x,-1)
assert sum(norm2(sub(x,mv(mm(mm(g,R),tr(g)),y))) for g in cube)/24==norm2(sub(x,y))/3

def move(x,axis,h,n):return tuple((v+h)%n if i==axis else v for i,v in enumerate(x))
ngeom=0
for L,n in product((3,5),(2,3,4)):
    N=L*n; roots=list(product(range(n),repeat=4)); root=lambda X:tuple(L*x for x in X)
    counts=Counter()
    ends=Counter()
    for X in roots:
      for a in range(4):
        x=root(X); ends[X]+=1;ends[move(X,a,1,n)]+=1
        for _ in range(L):
          counts[(x,a)]+=1;x=move(x,a,1,N)
        assert x==root(move(X,a,1,n))
    assert max(counts.values())==1 and set(ends.values())=={8}
    ngeom+=1
# Actual central sign pattern and period-compatible gauge to center for constant i,j.
ncenter=0
for n in (4,8):
  I=qs[0];i=(F(0),F(1),F(0),F(0));j=(F(0),F(0),F(1),F(0)); negI=tuple(-x for x in I)
  # constant i,j has -I plaquette everywhere
  assert quatmul(quatmul(quatmul(i,j),qi(i)),qi(j))==negI
  for X in product(range(n),range(n)):
    a,b=X
    h=lambda x,y:quatmul(qpow(i,x),qpow(j,y))
    for ax,V in enumerate((i,j)):
      Y=move(X,ax,1,n)
      transformed=quatmul(quatmul(h(a,b),V),qi(h(*Y)))
      assert transformed in (I,negI)
      ncenter+=1
    # V1=(-1)^X2; plaquette signs -1 including wrap.
    assert (-1)**b * (-1)**((b+1)%n)==-1
    ncenter+=1
# Scalar Schur price and next-pin inequalities.
rng=random.Random(818)
nscalar=0
for _ in range(200):
    L=rng.choice([3,5,7]);ell=2*(L-1);C=F(max(40,10*L**4*(8*ell+L)),L)
    A=F(rng.randrange(0,20),7);E=F(rng.randrange(0,20),11)
    assert 5*(8*A+8*L**4*ell*E+L**5*E)<=C*L*(A+E/2)
    Lp=rng.choice([3,5,7]);Cp=F(Lp**3*(Lp**2-1),8);d=1/(3*C);gap=min(F(1),d/Cp)
    pin=F(rng.randrange(0,20),5);grad=F(rng.randrange(0,20),3)
    assert gap*(pin+Cp*grad)<=pin+d*grad
    nscalar+=2
print(f"PASS exact Haar-conjugation algebra {nrot}, periodic straight geometry {ngeom}, central rough signs/gauge {ncenter}, scalar gap {nscalar}; sharp 1/3 control")
# Periodic minimal representatives and exact rational conjugation factor.
def disp(a,b,n):
    d=(a-b)%n
    return d-n if 2*d>n else d
def dist(x,y,n):return sum(abs(disp(a,b,n)) for a,b in zip(x,y))
nct=0
for n in (2,3,4,6):
    points=list(product(range(n),repeat=4)); zero4=(0,)*4
    anchors=[zero4,tuple(n-1 for _ in range(4)),tuple(i%n for i in range(4))]
    r=F(11,10)
    for a in anchors:
      reps={tuple(disp(x,y,n) for x,y in zip(b,a)) for b in points}
      assert len(reps)==len(points)
      for b in points:
        d=dist(a,b,n)
        for c in anchors:
          assert abs(r**(dist(a,c,n)-dist(b,c,n))-1)<=r**d-1
          nct+=1
# The fixed next Q' normalized bound, exact count.
for Lp in (3,5,7):
    assert Lp**4 * F(1,Lp**4)==1
    nct+=1
print(f"PASS periodic metric/CT factor and next normalized endpoint row {nct}")
