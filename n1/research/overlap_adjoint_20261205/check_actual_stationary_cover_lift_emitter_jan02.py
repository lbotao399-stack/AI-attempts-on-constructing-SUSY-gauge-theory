from fractions import Fraction as F
from collections import defaultdict
from random import Random
r=Random(20270102)
# Exact scalar cover kernels in one periodic coordinate. Products use
# original eligible endpoint lift and periodic intermediate point;
# all actual phases depend on true lift, not just torus endpoints.
def phase(n,cut,x,d):
    x0=(x-cut-1)%n; y0=(x+d-cut-1)%n
    return -1 if ((x0+d-y0)//n)%2 else 1
def kernel(n):
    out=[]
    for i in range(n):
      for _ in range(5):
        d=r.randint(-2*n,2*n)
        out.append((i,(i+d)%n,d,F(r.randint(-9,9),r.randint(1,9))))
    return out
def cover_prod(A,B):
    C=defaultdict(F)
    for i,j,l,u in A:
      for j2,k,m,v in B:
        if j==j2:C[i,k,l+m]+=u*v
    return C
def period(A,n,cut):
    C=defaultdict(F)
    for i,j,d,v in A:C[i,j]+=phase(n,cut,i,d)*v
    return C
for _ in range(48):
  n=r.randint(3,9);cut=r.randrange(n)
  A=kernel(n);B=kernel(n)
  C=cover_prod(A,B)
  for i,j,l,u in A:
    for j2,k,m,v in B:
      if j==j2:assert phase(n,cut,i,l)*phase(n,cut,j,m)==phase(n,cut,i,l+m)
  PA,PB=period(A,n,cut),period(B,n,cut)
  PC=period([(i,j,l,v) for (i,j,l),v in C.items()],n,cut)
  assert all(PC[i,k]==sum(PA[i,j]*PB[j,k] for j in range(n)) for i in range(n) for k in range(n))

# Fold marked gauge argument aliases ONCE at same endpoint lift, keeping
# long donor length for the triangle bound after allocation.
for _ in range(128):
  n=r.randint(4,12); K=r.randint(1,2); D=defaultdict(F);P=defaultdict(F)
  total_price=F(0)
  actual=[]
  for q in range(32):
    l=r.randrange(-2*n,2*n+1)
    marks=tuple(r.randrange(-3*n,3*n+1) for k in range(K))
    value=F(r.randint(-5,5),r.randint(1,5))
    e=tuple(m%n for m in marks)
    d=abs(l)+sum(abs(m) for m in marks)
    new=abs(l)+sum(min(x,n-x) for x in e)
    assert new<=d
    key=l,e
    D[key]+=value
    P[key]+=abs(value)
    # Use dyadic exponential at integer length for exact finite diagnostics.
    total_price += abs(value)*2**d
    actual.append((l,marks,value))
  assert sum(D.values())==sum(v for _,_,v in actual)
  assert all(abs(D[key])<=P[key] for key in D)
  folded=sum(abs(v)*2**(abs(l)+sum(min(x,n-x) for x in e)) for (l,e),v in D.items())
  assert folded<=total_price
# Duplicating a folded physical coefficient on every lift breaks exact
# signed sum, and can introduce an arbitrary uncontrolled winding weight.
assert (F(2)+F(3)) == 5
assert sum([F(5),F(5)])!=5
print('48 exact cover convolution/AP comparisons and 128 ordered physical mark fold/price diagnostics PASS')
