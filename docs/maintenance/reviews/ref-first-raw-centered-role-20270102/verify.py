"""Exact native paired site-contact monomial and mixed raw radius checks."""
from fractions import Fraction as F
from itertools import combinations
import random

# paired slots ordered per site: first 3 native plus pairs, last 3 minus.
# Polynomial keys are sorted tuples, coefficients exact real; phase/reversal
# have unit modulus, so phase i^n for mixed parity only needs degree signs
# to compare local norms (isolated bilinear is treated explicitly).
def add(X,Y):
    z=dict(X)
    for k,v in Y.items():z[k]=z.get(k,0)+v
    return {k:v for k,v in z.items() if v}
def scale(X,a):return {k:a*v for k,v in X.items() if a*v}
def mul(X,Y):
    z={}
    for a,x in X.items():
        for b,y in Y.items():
            if set(a)&set(b):continue
            s=(-1)**sum(i>j for i in a for j in b)
            k=tuple(sorted(a+b));z[k]=z.get(k,0)+s*x*y
    return {k:v for k,v in z.items() if v}
def B(i,j):
    if i//2!=j//2 or i==j:return 0
    return (1 if (i%12)<6 else -1)*(1 if i%2==0 else -1)
def wick_word(A):
    if not A:return {():F(1)}
    i,*rest=A
    z=mul({(i,):F(1)},wick_word(tuple(rest)))
    for j,k in enumerate(rest):
        if B(i,k):
            z=add(z,scale(wick_word(tuple(rest[:j]+rest[j+1:])),-(-1)**j*B(i,k)))
    return z
def wick(X):
    z={}
    for w,c in X.items():z=add(z,scale(wick_word(w),c))
    return z
def rad(X,r):return sum(abs(v)*r**len(k) for k,v in X.items())
def phase_even(X):return {k:v*(-1)**(len(k)//2) for k,v in X.items()}
def rev(X):return {k:v*(-1)**(len(k)*(len(k)-1)//2) for k,v in X.items()}
r=F(7,5)
for mask in range(1<<12):
    A=tuple(i for i in range(12) if (mask>>i)&1)
    p=sum(2*i in A and 2*i+1 in A for i in range(6))
    assert rad(wick_word(A),r)==r**len(A)*(1+r**-2)**p
# C_o local native ordered coefficient = -chirSign on first/second.
# After raw phase, original polynomial = -6 plus that coefficient twice.
for plus,indices in ((True,range(3)),(False,range(3,6))):
    Braw={():F(-6)}
    for j in indices:
        Braw[(2*j,2*j+1)]=F(-2 if plus else 2)
    out=rev(wick(Braw))
    assert () not in out and rad(out,r)==6*r*r
rng=random.Random(552)
checks=0
for _ in range(120):
    # arbitrary local mixed polynomial, includes repeated raw Grassmann slots.
    raw={():F(1)}
    for j in range(rng.randrange(1,10)):
        if rng.random()<.4:
            up=rng.randrange(2);idx=range(3) if up else range(3,6)
            term={():F(-6)}
            # physical raw C_t sign before phase; irrelevant for norm.
            term.update({(2*i,2*i+1):F(2 if up else -2) for i in idx})
        else:
            term={(rng.randrange(12),):F(rng.randrange(-3,4))}
        raw=mul(raw,term)
    assert rad(wick(raw),r)<=(1+r**-2)**6*rad(raw,r)
    # Cross-site complete blocks: B zero offsite, no intersite contacts.
    a=tuple(sorted(rng.sample(range(12),rng.randrange(0,10))))
    b=tuple(sorted(rng.sample(range(12,24),rng.randrange(0,10))))
    assert wick_word(a+b)==mul(wick_word(a),wick_word(b))
    checks+=1
print(f'PASS 4096 actual local paired monomials, both exact bilinear contact cancellations, {checks} mixed collision/cross-site radius checks')
