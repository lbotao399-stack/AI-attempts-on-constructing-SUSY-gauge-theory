"""Exact finite controls for smooth-guard germ algebra, not the physical chart.
Polynomial C^r plateau is an auxiliary rational fixture, not the October Chi.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from random import Random
import sympy as S

x=S.symbols('x')
r=4
# beta polynomial on transition [1,4], glues with r derivatives flat.
y=S.symbols('y')
poly=S.expand(1-S.integrate(y**r*(1-y)**r,(y,0,(x-1)/3))/S.integrate(y**r*(1-y)**r,(y,0,1)))
assert poly.subs(x,1)==1 and poly.subs(x,4)==0
for k in range(1,r+1):
    d=S.diff(poly,x,k)
    assert d.subs(x,1)==d.subs(x,4)==0

def plateau(z):
    if z<=1: return F(1)
    if z>=4: return F(0)
    return F(poly.subs(x,S.Rational(z.numerator,z.denominator)))

# true cone has support |u|<2at; auxiliary guard is flat on true ticket,
# supported |u|<4at; all products coincide before expansion, not labelwise.
count=0
for us in product(range(-9,10), repeat=2):
    q=[F(u*u,4) for u in us] # take at=1
    theta=plateau(q[0])*plateau(q[1])
    ticket=F(int(all(abs(u)<2 for u in us)))
    a=F(sum(us),7)
    assert ticket*(1+a)==ticket*(1+theta*a)
    if theta: assert all(abs(u)<4 for u in us)
    count+=1
assert plateau(F(9,4))>0 # old hard guard zero, enlarged guard nonzero
# Signed decomposition can have nonzero individual terms off the true ticket.
assert (F(2)-F(2))*(1+F(3)) == (F(2)-F(2))*(1+plateau(F(9,4))*3)
assert F(2)*(1+F(3)) != F(2)*(1+plateau(F(9,4))*3)

# jets are actual kth derivatives, not Taylor coefficients. Ordered unshuffle
# is bounded by binomial convolution and same amplitudes times sum of scales.
def mul(a,b):
    return [sum(F(comb(k,i))*a[i]*b[k-i] for i in range(k+1)) for k in range(r+1)]

def norm(a): return [abs(x) for x in a]

def add(a,b): return [x+y for x,y in zip(a,b)]

rng=Random(143208)
products_checked=0
for _ in range(256):
    B=[F(rng.randint(1,9),3) for _ in range(4)]
    D=[F(rng.randint(0,8),2) for _ in range(4)]
    jets=[[B[i]*D[i]**k*F(rng.randint(-4,4),4) for k in range(r+1)] for i in range(4)]
    j=[F(1)]+[F(0)]*r
    for a in jets: j=mul(j,a)
    amp=S.prod(B); rate=sum(D)
    assert all(abs(j[k])<=amp*rate**k for k in range(r+1))
    products_checked+=1

# The derivative bound for a cold local nilpotent exponential stays polynomial
# in grade amplitude. Test coefficientwise absolute actual jets in a truncated
# commutative algebra with scalar degree-one nilpotent generator.
exp_checked=0
for _ in range(256):
    B=F(rng.randint(1,20),3); D=F(rng.randint(0,8),2)
    nmax=rng.randint(1,9)
    j=[B*D**k*F(rng.randint(-4,4),4) for k in range(r+1)]
    powers=[[F(1)]+[F(0)]*r]
    for n in range(1,nmax+1): powers.append(mul(powers[-1],j))
    W=sum(B**n/F(factorial(n)) for n in range(nmax+1))
    assert W<=(nmax+1)*(1+B)**nmax
    for k in range(r+1):
        assert sum(abs(powers[n][k])/F(factorial(n)) for n in range(nmax+1))<=W*(nmax*D)**k
        if B<=1:
            assert sum(abs(powers[n][k])/F(factorial(n)) for n in range(1,nmax+1))<=B*D**k*sum(F(n**r,factorial(n)) for n in range(1,nmax+1))
    exp_checked+=1

# Independent weighted coefficient sup vs aggregate check: finite individual
# source coefficient majorants may be multiplied before integrating.
# Two primitive events sharing the same warning are not independent.
prob=F(1,7)
assert prob != prob**2
print(f'PASS: {count} plateau/ticket checks; {products_checked} product jets; {exp_checked} nilpotent graded exponent jets; plateau-boundary, signed-term and shared-warning negative controls')

# Actual one-joint-event Cauchy--Schwarz (squared form); shared warnings
# have one event and one root probability, never one independent product.
for _ in range(192):
    weights=[F(rng.randint(1,7)) for _ in range(8)]
    weights=[w/sum(weights) for w in weights]
    event=[rng.randrange(2) for _ in weights]
    faces=[F(rng.randint(1,8)) for _ in weights]
    moment=rng.randrange(5)
    lhs=sum(w*e*f**moment for w,e,f in zip(weights,event,faces))
    prob=sum(w*e for w,e in zip(weights,event))
    rhs=sum(w*f**(2*moment) for w,f in zip(weights,faces))
    assert lhs**2<=prob*rhs
# Charge repeated occurrences by their counts, not union cover: arbitrary
# multiplicity of one support can keep union cover identically 1.
for m in range(1,25):
    k=4; eps=F(1,3)
    # single term of exp(eps*m), rational lower bound of the exponential
    series=sum((eps*m)**n/F(factorial(n)) for n in range(15))
    assert m**k<=F(factorial(k))*eps**(-k)*series
# Equality on closed set {y=0} is not equality of transverse derivatives.
y=S.symbols('y')
assert (x+y).subs(y,0)==x and S.diff(x+y,y)!=S.diff(x,y)
print('PASS: 192 shared-event moment checks; 24 repeated-occurrence reserve checks; closed-domain derivative negative control')
