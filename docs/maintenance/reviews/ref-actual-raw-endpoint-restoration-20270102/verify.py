"""Exact noncommuting two-endpoint power and raw edge defect identities."""
from fractions import Fraction as F
import random
rng=random.Random(2931)
def add(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sc(s,A): return [[s*x for x in a] for a in A]
def mul(A,B): return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def ident(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def mats(n): return [[F(rng.randint(-3,3),rng.randint(1,4)) for j in range(n)] for i in range(n)]
def power(A,n):
    x=ident(len(A))
    for _ in range(n): x=mul(x,A)
    return x
count=0
for dim in (2,3,4):
 for trial in range(15):
    Hstar=mats(dim); ds=[mats(dim) for _ in range(3)]
    H=Hstar
    for d in ds: H=add(H,d)
    T=add(ident(dim),sc(F(-1,256),mul(H,H)))
    Ts=add(ident(dim),sc(F(-1,256),mul(Hstar,Hstar)))
    dt=add(T,sc(-1,Ts))
    leaves=[sc(F(-1,256),add(mul(H,d),mul(d,Hstar))) for d in ds]
    out=sc(0,dt)
    for d in leaves: out=add(out,d)
    assert out==dt
    for k in range(6):
      rhs=sc(0,H); lhs=add(mul(H,power(T,k)),sc(-1,mul(Hstar,power(Ts,k))))
      for d,leaf in zip(ds,leaves):
        rhs=add(rhs,mul(d,power(Ts,k)))
        for j in range(k):
          rhs=add(rhs,mul(mul(mul(H,power(T,j)),leaf),power(Ts,k-1-j)))
      assert rhs==lhs
      count+=1
print(f'{count} exact noncommuting bilateral raw-endpoint Wilson power checks PASS')
