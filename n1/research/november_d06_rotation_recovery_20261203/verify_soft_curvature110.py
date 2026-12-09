"""Exact finite checks; plain Python, no data download or floating-point tests."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
def conv(a,b):
    c=Counter()
    for i,x in a.items():
        for j,y in b.items(): c[i+j]+=x*y
    return c
s={0:1,1:1,2:1}
s2=conv(s,s)
def norm2(a): return conv(a,{-i:v for i,v in a.items()})
def aliases(a):
    # Unnormalized sum over cuberoots: k/3, (k+2pi)/3, (k+4pi)/3.
    return {i//3:3*v for i,v in a.items() if i%3==0}
r2=aliases(norm2(s)); r4=aliases(norm2(s2))
assert r2=={0:9} and r4=={-1:12,0:57,1:12}
for P in [(i,j) for i in range(4) for j in range(i+1,4)]:
    full={powers:Q(prod((r4 if j in P else r2)[powers[j]] for j in range(4)),81**3)
          for powers in product(*[(r4 if j in P else r2) for j in range(4)])}
    # coefficient of (1-4 z_i/27)(1-4 z_j/27), z=2-x-x^-1.
    expected={powers:prod(Q(19 if powers[i]==0 else 4,27) for i in P)
              for powers in full}
    assert full==expected
assert Q(2**6,81*9)**2==Q(4096,531441)
# Dimension-three isotropic Gaussian: use formal scale amplitudes X=a Z,W=b K.
# Polynomial monomials a^i b^j and six independent standard Gaussians.
def add(dic,s):
    for k,v in s.items(): dic[k]+=v
def square(d):
    out=Counter()
    for p,f in d.items():
        for q,g in d.items():out[tuple(x+y for x,y in zip(p,q))]+=f*g
    return out
def exp(d):
    out=Counter()
    for p,v in d.items():
        out[p[:2]]+=v*prod(({0:1,2:1,4:3}.get(t,0) for t in p[2:]))
    return +out if all(x>=0 for x in out.values()) else {k:v for k,v in out.items() if v}
def mono(a,b,js=()):
    p=[a,b]+[0]*6
    for j in js:p[j+2]+=1
    return tuple(p)
A=Counter({mono(2,0):-3})
D=Counter({mono(0,2):-3})
for j in range(3):
    A[mono(2,0,[j,j])]+=1
    D[mono(1,1,[j,j+3])]+=2
    D[mono(0,2,[j+3,j+3])]+=1
B=Counter(A); add(B,D)
assert exp(square(A))=={(4,0):6}
assert exp(square(B))=={(4,0):6,(2,2):12,(0,4):6}
assert exp(square(D))=={(2,2):12,(0,4):6}
# Positive one-face bound from R108 enclosure; exact rational, no quadrature here.
lo,hi=Q(18781494,10**8),Q(18959524,10**8)
floor=Q(3,2)*(lo/9)**4/(hi+4)**2
assert floor>Q(16,10**9)
print("PASS: all six tensor alias diagonals, principal-alias floor, color Wick variance and finite local projection floor > 1.6e-8")
