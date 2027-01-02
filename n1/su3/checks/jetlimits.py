"""Finite diagonal chain rule and graded scalar correction with spectators."""
from itertools import product
from math import factorial
from fractions import Fraction as F
import sympy as sp

x=sp.Symbol("x")
xs=sp.symbols("x:3")
def derivative(f, orders):
    for xi, n in zip(xs,orders):
        f=sp.diff(f,xi,n)
    return f
def pull(f):
    return f.subs(dict.fromkeys(xs,x))
profile = (xs[0]-2*xs[1]+4*xs[2]+3)**6
parent=F(7,11)
child=F(3,17)
for gamma in product(range(2),repeat=3):
    h=derivative(profile,gamma)
    for n in range(4):
        direct=child**sum(gamma)*parent**n*sp.diff(pull(h),x,n)
        rhs=0
        for b in product(range(n+1),repeat=3):
            if sum(b)!=n:
                continue
            alpha=[i+k for i,k in zip(b,gamma)]
            coeff=F(factorial(n))
            for k in b:
                coeff/=factorial(k)
            rhs+=(child/parent)**sum(gamma)*coeff*parent**sum(alpha)*pull(derivative(profile,alpha))
        assert sp.expand(direct-rhs)==0

# Six odd sources and an even source. Include products with a single fixed
# spectator, whose empty expectation is zero. Values are exact rationals.
odd=63
def add(*args):
    out={}
    for a in args:
        for i,v in a.items():
            out[i]=out.get(i,0)+v
    return {i:v for i,v in out.items() if v}
def scale(a,r):
    return {i:v*r for i,v in a.items()}
def mul(a,b):
    out={}
    for i,v in a.items():
        for k,w in b.items():
            if i&k: continue
            n=sum(((k&odd)&((1<<j)-1)).bit_count() for j in range(6) if i>>j&1)
            out[i|k]=out.get(i|k,0)+(-1)**n*v*w
    return add(out)
def series(a,log=False):
    p={0:F(1)}
    out={} if log else p
    for j in range(1,8):
        p=mul(p,a)
        out=add(out,scale(p,F((-1)**(j+1),j) if log else F(1,factorial(j))))
    return out
def mean(seq):
    return scale(add(*seq),F(1,len(seq)))
base={0:1,9:7,6:11,12:5,18:9,24:-3,36:2,64:1,96+1:3,127:-7}
spect={5:4,17:3,96+1:2,9:11}
left=[{3:v,6:2*v+3,64:v*v} for v in range(3)]
right=[{24:v+2,48:v-2} for v in range(3)]
C=[add(l,r) for l,r in zip(left,right)]
Z=[mul(series(scale(c,-1)),base) for c in C]
K=[series(add(z,{0:-1}),True) for z in Z]
for c,k,l,r,z in zip(C,K,left,right,Z):
    d=add(c,scale(mean(C),-1))
    assert d==add(mean(K),scale(k,-1))
    assert mul(series(d),z)==series(mean(K))
    assert mul(series(d),mul(series(scale(c,-1)),spect))==mul(series(scale(mean(C),-1)),spect)
    assert series(d)==mul(series(add(l,scale(mean(left),-1))),series(add(r,scale(mean(right),-1))))
assert mul({2:1},{1:1})=={3:-1}
print("diagonal chain rule, graded translation average, null spectator and two-half product passed")
