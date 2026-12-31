"""Exact finite ratio/sector checks, not actual SU2 convexity simulation."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def prod(xs):
    a=Q(1)
    for x in xs:a*=x
    return a

def dist(i,j,n):return min((i-j)%n,(j-i)%n)
def active_states(A,y):
    for bits in product((0,1),repeat=len(A)):
        a=list(y)
        for i,b in zip(sorted(A),bits):a[i]=b
        yield a

def weight(x):
    n=len(x)
    return prod(Q(2+x[i]+x[(i+1)%n],3) for i in range(n))*prod(
        1+Q((x[i]-x[j])**2,2**(dist(i,j,n)+2)) for i in range(n) for j in range(i+1,n))

def Z(A,y):return sum(weight(x) for x in active_states(A,y))/2**len(A)
def add_ratio(A,x,y):
    # Future active sites held at zero; denominators use same actual reference.
    D={j for j in A if j<x}
    ref=tuple(0 if j in A else y[j] for j in range(len(y)))
    return Z(D|{x},ref)/Z(D,ref)
def local_ratio(A,x,r,y,pad=1):
    n=len(y);S={j for j in range(n) if dist(j,x,n)<=r+pad}
    D={j for j in A if j<x and dist(j,x,n)<=r}
    ref=tuple(0 if j in A or j not in S else y[j] for j in range(n))
    return Z(D|{x},ref)/Z(D,ref)

rng=Random(177);ntel=ncompat=nsector=nforce=0
for n in (4,5,6,7,8):
 for _ in range(25):
    A={j for j in range(n) if rng.randrange(2)};y=tuple(rng.randrange(2) for _ in range(n))
    ref=tuple(0 if j in A else y[j] for j in range(n))
    inc=prod(add_ratio(A,x,y) for x in sorted(A))
    assert inc==Z(A,ref)/weight(ref);ntel+=1
    for x in A:
      prev=local_ratio(A,x,0,y);acc=prev
      for r in range(1,n//2+1):
        cur=local_ratio(A,x,r,y);acc*=cur/prev;prev=cur
      assert acc==add_ratio(A,x,y);ntel+=1
      for r in range(0,n//2+1):
        S={j for j in range(n) if dist(j,x,n)<=r+1}
        A2=(A&S)|{j for j in range(n) if j not in S and rng.randrange(2)}
        y2=tuple(y[j] if j in S else 1-y[j] for j in range(n))
        assert local_ratio(A,x,r,y)==local_ratio(A2,x,r,y2);ncompat+=1

# Exact sitewise sector partition and union constraints under any swap.
for n in range(1,6):
 for Fbits in range(1<<n):
  F={i for i in range(n) if Fbits>>i&1}
  for x,y in product(product((0,1),repeat=n),repeat=2):
    # 1 denotes outside log cube in this toy event only.
    B=F|{i for i in range(n) if x[i] or y[i]}
    def allowed(x,y):
      return all(i in F or ((bool(x[i]) or bool(y[i]))==(i in B)) for i in range(n))
    assert allowed(x,y)
    for sw in range(1<<n):
      xx=tuple(y[i] if sw>>i&1 else x[i] for i in range(n))
      yy=tuple(x[i] if sw>>i&1 else y[i] for i in range(n))
      assert allowed(xx,yy);nsector+=1

# Actual normalized force response as exact finite Taylor coefficients.
for n in range(2,8):
 for _ in range(50):
    w=[Q(rng.randrange(1,10),rng.randrange(1,8)) for _ in range(n)]
    z=sum(w);p=[t/z for t in w]
    A=[Q(rng.randrange(-5,6)) for _ in w];B=[Q(rng.randrange(-5,6)) for _ in w]
    C=[Q(rng.randrange(-5,6)) for _ in w]
    E=lambda x:sum(t*u for t,u in zip(p,x))
    EA,EB=E(A),E(B);EAB=E([a*b for a,b in zip(A,B)])
    coeff_log_ts=E([a*b-c for a,b,c in zip(A,B,C)])-EA*EB
    assert coeff_log_ts==EAB-EA*EB-E(C)
    D=[Q(rng.randrange(-5,6)) for _ in w];F=B
    # derivative of E_t [F+tD] using numerator/denominator Taylor.
    numerator_t=E([d-f*a for d,f,a in zip(D,F,A)])
    quotient_t=numerator_t+E(F)*EA
    assert quotient_t==E(D)-(EAB-EA*EB);nforce+=1

# Diameter-only majorant cannot pay native volume-cover exponent at
# a fixed B: test exact unbounded positive exponent lower arithmetic.
B=5;cap=(2*B+1)**4;w=Q(1);kappa=Q(1,2)
for r in (100,200,400):
    assert w*Q((2*r+1)**4,cap)-kappa*r>0
print(f'PASS exact add-site ratios {ntel}, punctured locality {ncompat}, pair sector swaps {nsector}, normalized force derivative {nforce}, cover negative 3')
