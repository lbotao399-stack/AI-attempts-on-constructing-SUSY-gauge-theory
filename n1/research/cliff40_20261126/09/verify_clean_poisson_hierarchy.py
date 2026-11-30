from fractions import Fraction as F
from random import Random
from math import factorial
import sympy as S
rng=Random(143)
x=S.symbols('x')
# Exact hard interval Neumann identity for uniform measure and
# polynomial marks (finite algebra control, not actual strict gauge law).
def E(p):
    q=S.Poly(S.expand(p),x)
    return sum((v/F(k+1) if k%2==0 else 0) for (k,),v in q.terms())
def up(p):
    # -u''=p-Ep; u'(-1)=u'(1)=0
    f=S.integrate(-(p-E(p)),x)
    f=S.expand(f-f.subs(x,-1))
    assert f.subs(x,-1)==0 and f.subs(x,1)==0
    return f
def Gamma(a,b):return S.expand(up(a)*S.diff(b,x))
def partitions(S0):
    if not S0:
        yield []
        return
    a,*rest=S0
    for P in partitions(rest):
        yield [{a}]+P
        for k in range(len(P)):
            yield [P[i]|({a} if i==k else set()) for i in range(len(P))]
def cumul(marks):
    out=0
    for P in partitions(list(range(len(marks)))):
        out+=(-1)**(len(P)-1)*factorial(len(P)-1)*S.prod(E(S.prod(marks[i] for i in B)) for B in P)
    return S.simplify(out)
rec=0
for m in range(2,7):
    for _ in range(5):
        marks=[sum(S.Rational(rng.randrange(-4,5),5)*x**k for k in range(4)) for i in range(m)]
        lhs=cumul(marks)
        rhs=sum(cumul([Gamma(marks[0],marks[j])]+[marks[i] for i in range(1,m) if i!=j]) for j in range(1,m))
        assert S.simplify(lhs-rhs)==0
        rec+=1
# Weighted Hessian symmetry and two separate-index control.
for _ in range(300):
    n=5; H=[[F(0) for i in range(n)] for j in range(n)]
    for i in range(n):
        for j in range(i,n):
            H[i][j]=H[j][i]=F(rng.randrange(-10,11),7)
    w=[F(11,10)**i for i in range(n)]
    row=sum(w[i]**2*H[i][j]**2 for i in range(n) for j in range(n))
    col=sum(w[j]**2*H[i][j]**2 for i in range(n) for j in range(n))
    assert row==col
    B=[F(rng.randrange(-5,6),7) for i in range(n)]
    vec=[w[i]*sum(H[i][j]*B[j] for j in range(n)) for i in range(n)]
    assert sum(v*v for v in vec)<=row*sum(b*b for b in B)
# Exact diagonal reflected-wall boundary relation for a strict convex
# one-dimensional analytic model.
a=S.symbols('a',positive=True)
u1=1-S.exp((x*x-a*a)/2)
u2=S.diff(u1,x);u3=S.diff(u2,x)
assert S.simplify(-u2+x*u1-x)==0
for edge in (-a,a):
    assert S.simplify(u1.subs(x,edge))==0
    assert S.simplify(u3.subs(x,edge)+(1+a*a))==0
    assert S.simplify((u3-x*u2+1).subs(x,edge))==0
# One far factor survives arbitrary later contractions; factorial
# number of terms without assuming spatial factor at every step.
from itertools import permutations
orders=0
for m in range(2,9):
    far=m-1
    q=F(1,7)
    for order in permutations(range(1,m)):
        weights=F(1); weighted=True
        for i in order:
            if i==far:
                assert weighted
                weighted=False; weights*=q
            weights*=F(3,11)
        assert weights==q*F(3,11)**(m-1)
        orders+=1
print(f'PASS {rec} exact polynomial hard-Neumann cumulant recursions, 300 weighted Hessian symmetry/product controls, 2 strict-convex repeated-wall traces, {orders} far-extraction order controls')
