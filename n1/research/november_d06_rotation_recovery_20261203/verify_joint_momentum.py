"""Exact finite checks of the joint spectral profile, not a cutoff/volume proof."""
from fractions import Fraction as F
from itertools import product
from math import prod
import sympy as S

x,y,s=S.symbols('x y s', real=True)
integrand=(x*x-y*y)**2+(x*x+y*y-2*s*s)**2
v=S.factor(S.integrate(S.integrate(integrand,(y,-s,s)),(x,s,1))/(16*s))
p=S.Rational(1,20)-s*s/6+S.Rational(23,60)*s**4-S.Rational(4,15)*s**5
assert S.simplify(v-p)==0
assert S.Rational(3,2)*S.integrate(s*s*p,(s,0,1))==S.Rational(1,140)
assert p.subs(s,0)==S.Rational(1,20) and p.subs(s,1)==0
# Exact real rank-two Hodge projections and their pair traces.
vec=[]
for a,b in product(range(-4,5),repeat=2):
    a,b=F(a,5),F(b,5); d=1+a*a+b*b
    vec.append((2*a/d,2*b/d,(1-a*a-b*b)/d))
def proj(a):
    assert sum(t*t for t in a)==1
    return [[F(i==j)-a[i]*a[j] for j in range(3)] for i in range(3)]
n=0
for a,b in product(vec,repeat=2):
    A=proj(a); B=proj(b)
    assert sum(A[i][j]*B[j][i] for i,j in product(range(3),repeat=2))==1+sum(u*v for u,v in zip(a,b))**2
    n+=1
# Exact nonnegative profile on rational samples (positivity is proved by integral).
m=0
for d in range(1,101):
    for i in range(d+1):
        r=F(i,d)
        val=F(1,20)-r*r/6+F(23,60)*r**4-F(4,15)*r**5
        assert val>=0
        m+=1
print('PASS: profile primitive, boundary and integrated local constant; rank-two projection pairs',n,'; rational profile samples',m)
