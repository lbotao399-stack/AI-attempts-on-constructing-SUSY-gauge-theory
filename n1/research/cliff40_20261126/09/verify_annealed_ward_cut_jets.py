from fractions import Fraction as F
from itertools import product
from math import factorial

# Exact finite quotient recurrence by multi-index polynomial coefficients,
# distinct formal composition parameters (not commuted physical operators).
def add(a,b):
    c=a.copy()
    for k,v in b.items(): c[k]=c.get(k,F(0))+v
    return {k:v for k,v in c.items() if v}
def mul(a,b):
    c={}
    for i,u in a.items():
        for j,v in b.items():
            k=tuple(x+y for x,y in zip(i,j))
            c[k]=c.get(k,F(0))+u*v
    return {k:v for k,v in c.items() if v}
m=0
for r in range(1,5):
    ids=list(product(range(2),repeat=r))
    zero=(0,)*r
    for seed in range(20):
        z={k:F((seed+sum((i+1)*v for i,v in enumerate(k)))%7-3) for k in ids}
        z[zero]=F(1+seed%5)
        f={k:F((seed*3+sum((i+2)*v for i,v in enumerate(k)))%11-5,3) for k in ids}
        n=mul(z,f)
        for k in ids:
            rec=sum((z[i]*f[j] for i in ids if i!=zero
                     for j in ids if tuple(x+y for x,y in zip(i,j))==k),F(0))
            assert z[zero]*f[k]==n.get(k,F(0))-rec
            m+=1

# Finite differences of arbitrary multilinear polynomial in distinct ordered
# parameters recover the full coefficient times h^r exactly.
d=0
for r in range(1,6):
    ids=list(product(range(2),repeat=r))
    for seed,h0 in product(range(5),range(1,7)):
        h=F(h0,7)
        p={k:F((seed+sum((i+1)*v for i,v in enumerate(k)))%17-8,5) for k in ids}
        def eval_(b): return sum((c*prod_([h*x if power else F(1) for x,power in zip(b,k)]) for k,c in p.items()),F(0))
        def prod_(xs):
            z=F(1)
            for x in xs:z*=x
            return z
        delta=sum(((-1)**(r-sum(b))*eval_(b) for b in ids),F(0))
        assert delta==p[(1,)*r]*h**r
        d+=1

e=0
for M,r,Kp,Mp0 in product(range(1,10),range(1,6),range(4),range(4)):
    K=M+r+3+Kp
    Mp=M+K*r+1+Mp0
    assert K*r-Mp<=-M-1 and r+2-K<=-M-1
    e+=1
print(f"PASS {m} exact quotient coefficient, {d} mixed corner difference, {e} exponent margin cases")

g=0
for a,u,v in product(range(10),repeat=3):
    if a<=u and a<=v:
        assert a*a<=u*v
        g+=1
p=0
for r in range(1,6):
    for ds in product(range(5),repeat=r):
        D=max(ds)
        assert sum(ds)<=r*D
        p+=1
print(f"PASS {g} geometric mean payments, {p} mark maximum shell reserves")
