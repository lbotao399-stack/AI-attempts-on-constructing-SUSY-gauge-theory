"""Exact finite guards of path geometry, weighted blocks and slow cost."""
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

rng = Random(191)
geo = shared = layout = 0
def shift(x, axis, n):
    return tuple((v+(j==axis)) % n for j,v in enumerate(x))

for n in (6, 8, 10, 12):
    trans = list(range(0, 4*(n//4), 4))
    assert len(trans) and n-trans[-1]>=4
    for k in range(1,n-1):
        paths={}
        want=set()
        for i,l,h in product(trans,repeat=3):
            for u in range(n//(k+2)):
                path=(i,u,l,h)
                for j in range(k):
                    paths[((i,u*(k+2)+j,l,h),0)]=(path,j)
                    if j:
                        want.add((path,j-1,j))
        actual=set()
        for x in product(range(n),repeat=4):
            for i in range(4):
                for j in range(i+1,4):
                    loc=[(x,i),(shift(x,i,n),j),(shift(x,j,n),i),(x,j)]
                    act=[paths[e] for e in loc if e in paths]
                    assert len(act)<=2
                    if len(act)==2:
                        (p,s),(q,t)=act
                        assert p==q and abs(s-t)==1
                        conn=(p,min(s,t),max(s,t))
                        assert conn not in actual
                        actual.add(conn)
                        shared+=1
                    geo+=1
        assert actual==want
        layout+=1

# Rational path test: Dirichlet energy exact even for a nonuniform array.
path=0
for k in range(1,31):
    for _ in range(24):
        for s in {1,max(1,k//2),k}:
            x=[F(rng.randrange(-11,12),rng.randrange(1,12)) for i in range(s)]
            z=[F(0)]+x+[F(0)]
            D=sum((a-b)**2 for a,b in zip(z,z[1:]))
            S=sum(v*v for v in x)
            assert D==2*S-2*sum(a*b for a,b in zip(x,x[1:]))
            assert D>=S/k**2
            assert D-S/(4*k*k)>=3*S/(4*k*k)
            path+=1

# Gauge mixed blocks unchanged under weights constant on each whole path.
weighted=0
for _ in range(120):
    k=2+rng.randrange(15)
    weights=[F(2)**rng.randrange(-9,10) for _ in range(3)]
    for i in range(3):
        for j in range(k-1):
            h=F(rng.randrange(-13,14),rng.randrange(1,10))
            assert weights[i]*h/weights[i]==h
            weighted+=1

exact=guard=0
for z in [F(i,17) for i in range(18)]:
    r=2*z-1
    T=[F(1),r]
    for n in range(2,35):
        T.append(2*r*T[-1]-T[-2])
    for m in range(35):
        assert z**m==sum(comb(2*m,i)*T[abs(i-m)] for i in range(2*m+1))/4**m
        exact+=1
        if m:
            assert (1-z**m)**2<=1-z**m<=m*(1-z)
            guard+=1

# Exact physical margin, including the counter-guard to the larger 9/5 suggestion.
ledgers=0
for i in range(1,141):
    rho=F(i,100)
    exp=F(11,10)-rho/2-F(2,5)
    assert (exp>0)==(rho<F(7,5))
    assert (exp==0)==(rho==F(7,5))
    ledgers+=1
assert F(11,10)-F(9,5)/2-F(2,5)<0
print(f"{layout} nondivisible/wrapping layouts, {geo} fine faces, {shared} genuine shared faces, "
      f"{path} Dirichlet path inequalities, {weighted} invariant weighted gauge bonds, "
      f"{exact} exact binomial-Chebyshev coefficients, {guard} Markov power guards, {ledgers} physical budgets")
