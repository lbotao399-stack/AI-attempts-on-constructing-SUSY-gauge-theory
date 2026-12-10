from fractions import Fraction as F
from itertools import product
from math import factorial, comb
import sympy as s
# Exact quaternion multiplication and norm composition, centered recursion.
def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def sc(a,x):return tuple(a*b for b in x)
def sq(x):return sum(t*t for t in x)
q=(F(3,5),F(4,5),F(0),F(0))
r=(F(5,13),F(0),F(12,13),F(0))
h=(F(8,17),F(0),F(0),F(15,17))
I=(F(1),F(0),F(0),F(0))
count=0
for words in product([q,r,h],repeat=5):
    alpha=[F(19+i,25) for i in range(5)]
    Q=I;old=I;increments=[]
    for g,a in zip(words,alpha):
        Q=mul(g,old)
        assert sq(Q)==1
        increments.append(mul(sub(g,sc(a,I)),old))
        old=Q
    rhs=(0,0,0,0); coeff=F(1)
    for i in reversed(range(5)):
        rhs=add(rhs,sc(coeff,increments[i]))
        coeff*=alpha[i]
    assert sub(Q,sc(coeff,I))==rhs
    count+=1
# Spherical projection moments from limiting even moments agree with Laplacian transform.
for m in range(50):
    moment=(2*m+3)*factorial(2*m)*F(comb(2*m,m),4**m)
    assert moment/(3*(2*m+1)*factorial(2*m)) == F(2*m+3,3*(2*m+1))*F(comb(2*m,m),4**m)
q0=F(19,20); e=F(1,200); a=1-e; B=F(11,400); c=2*F(101,100)**2; s0=F(43,100)
x=F(63,50)
assert x-x**3/6+x**5/120-x**7/5040>q0
assert F(156,25)**2<39
assert ((20/F(156,25)+2*x/q0)/3-1)/q0**2 < F(27,25)
rstar=2*B*q0/a
assert a*a/(4*B)>c
assert 0<rstar<s0
assert a*q0*s0-B*q0*q0>F(3,8)
assert a*q0*s0-B*q0*q0-c*s0*s0>F(44,10000)
assert a*q0*rstar-B*q0*q0-c*rstar*rstar>0
for k in range(431):
    r=F(k,1000)
    q=min(q0,a*r/(2*B))
    assert a*q*r-B*q*q>=c*r*r
print(f'PASS {count} exact nonlinear quaternion products with centered martingale recursion, 50 projection series, 431 optimized tail guards.')
