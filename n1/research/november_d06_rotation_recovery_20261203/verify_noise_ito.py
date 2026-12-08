"""Independent exact finite likelihood differentiation and covariance identities."""
from fractions import Fraction as F
import random
r = random.Random(8502)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(a,s): return tuple(x*s for x in a)
def mean(w,x): return sum(p*a for p,a in zip(w,x))
def unit():
    v=[F(r.randrange(-4,5),r.randrange(1,5)) for _ in range(3)]
    n=dot(v,v)
    return ((1-n)/(1+n),*(2*x/(1+n) for x in v))
checks=0
for _ in range(256):
    n=r.randrange(2,9)
    w=[F(r.randrange(1,9)) for i in range(n)]
    w=[p/sum(w) for p in w]
    z=[unit() for i in range(n)]
    f=[F(r.randrange(-8,9),r.randrange(1,6)) for i in range(n)]
    assert all(dot(x,x)==1 for x in z)
    m=mean(w,f)
    mu=tuple(mean(w,[x[j] for x in z]) for j in range(4))
    grad=tuple(mean(w,[(a-m)*x[j] for a,x in zip(f,z)]) for j in range(4))
    dt=-F(1,2)*mean(w,[(a-m)*dot(x,x) for a,x in zip(f,z)])
    # Exact quotient differentiation, in measurement coordinate j.
    lap=F(0)
    for j in range(4):
        A=mean(w,[a*x[j]*x[j] for a,x in zip(f,z)])
        B=mean(w,[a*x[j] for a,x in zip(f,z)])
        C=mean(w,[x[j]*x[j] for x in z])
        lap += A-2*B*mu[j]-m*C+2*m*mu[j]**2
    assert dt+dot(mu,grad)+lap/2==0
    checks+=1
    # Conditional mass derivative for an additive score f is the same quotient derivative.
    derivative=tuple(mean(w,[a*x[j] for a,x in zip(f,z)])-m*mu[j] for j in range(4))
    assert derivative==grad
    checks+=1
print("PASS root exact likelihood Ito drift and mixed mass derivative:",checks)
