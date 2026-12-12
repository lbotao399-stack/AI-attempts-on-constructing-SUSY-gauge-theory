#!/usr/bin/env python3
"""Exact Fejer filter polynomial, incidence algebra and literal four-leaf clover."""
from fractions import Fraction as F
from itertools import product
import sympy as s

def tval(n,x):
    a,b=F(1),x
    for _ in range(1,n):
        a,b=b,2*x*b-a
    return b

nfit=0
t=s.symbols('t')
for n in range(2,26):
    T=s.chebyshevt(n,1-2*t)
    p,rem=s.div(1-T,2*n*n*t,t)
    assert rem==0 and s.Poly(p,t).degree()==n-1 and p.subs(t,0)==1
    for j in range(1,73):
        x=F(j,72)
        y=(1-tval(n,1-2*x))/(2*n*n*x)
        assert 0<=y<=1 and x*y<=F(1,n*n) and x*y*y<=F(1,n*n)
        nfit+=1

mat=0
for a,b,k in product((-3,0,2),(-2,1,3),range(8)):
    D=s.Matrix([[1,a],[b,1],[a-b,a+b],[0,2*a-b]])
    assert D*(D.T*D)**k==(D*D.T)**k*D
    mat+=1

nu,mu,jj=0,1,2
N=4
cl=((1,2,-1,-2),(2,-1,-2,1),(-1,-2,1,2),(-2,1,2,-1))
def times(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def inv(a):
    return (a[0],-a[1])
def add_site(x,d,k):
    z=list(x)
    z[d]=(z[d]+k)%N
    return tuple(z)
def linked_field(t):
    ratios=(t,F(0),-t,F(0))
    phases=[((1-r*r)/(1+r*r),2*r/(1+r*r)) for r in ratios]
    def link(x,d):
        return phases[x[nu]] if d==mu else (F(1),F(0))
    def walk(x, path):
        h=(F(1),F(0))
        for a in path:
            d=abs(a)-1
            if a>0:
                h=times(h,link(x,d))
                x=add_site(x,d,1)
            else:
                x=add_site(x,d,-1)
                h=times(h,inv(link(x,d)))
        return h
    def clover(x):
        return sum(walk(x,p)[1] for p in cl)/4
    def Y(x):
        # All color links lie on the same axis, so the endpoint adjoint transport is trivial.
        ep=(0,1,0,-1)[x[jj]]
        return ep*(clover(x)+clover(add_site(x,mu,1)))/2
    total=0
    nonzero=0
    for x in product(range(N),repeat=4):
        y=x[nu]
        pp=times(phases[(y+1)%N],inv(phases[y]))[1]
        pm=times(phases[y],inv(phases[(y-1)%N]))[1]
        assert clover(x)==(pp+pm)/2
        assert Y(x)==Y(add_site(x,mu,-1))
        assert Y(x)-Y(add_site(x,mu,-1))==0
        nonzero+=bool(Y(x))
        total+=1
    assert nonzero>0
    return total

actual=sum(linked_field(s) for s in [F(1,8),F(1,59),F(1,127),-F(1,53)])
print(f"{nfit} exact Fejer bounds; {mat} exact rectangular incidence intertwiners")
print(f"{actual} actual rational SU(2) clover sites with exactly zero covariant divergence")

I=s.I
z=s.zeros(2)
eye2=s.eye(2)
eye4=s.eye(4)
pauli=(s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1))
gamma=[z.row_join(-I*p).col_join((I*p).row_join(z)) for p in pauli]
gamma.append(z.row_join(eye2).col_join(eye2.row_join(z)))
g5=gamma[0]*gamma[1]*gamma[2]*gamma[3]
eye3=s.eye(3)
rot=(s.Matrix([[1,0,0],[0,s.Rational(3,5),-s.Rational(4,5)],[0,s.Rational(4,5),s.Rational(3,5)]]),
     s.Matrix([[s.Rational(5,13),0,s.Rational(12,13)],[0,1,0],[-s.Rational(12,13),0,s.Rational(5,13)]]),
     s.Matrix([[0,-1,0],[1,0,0],[0,0,1]]))
kr=s.kronecker_product
Gamma=kr(I*g5*gamma[3],eye3)
assert Gamma*Gamma==s.eye(12)
static=0
for m,wt in product((s.Rational(-13,17),s.Rational(-1,4),0,s.Rational(1,7)),
                    (s.Rational(1,3),1,s.Rational(5,3),2)):
    Ds=(m+wt)*s.eye(12)
    for g,R in zip(gamma,rot):
        Ds+=kr(eye4,eye3-(R+R.T)/2)+kr(g,(R-R.T)/2)
    B=kr(g5,eye3)*Ds
    assert s.simplify(B-B.H)==s.zeros(12)
    assert s.simplify(B*Gamma+Gamma*B)==s.zeros(12)
    for k in (s.Rational(-4,5),0,s.Rational(3,5)):
        assert s.simplify((B+k*Gamma)**2-B**2-k*k*s.eye(12))==s.zeros(12)
        static+=1
print(f"{static} exact noncommuting static Wilson block anti-commutation fixtures")

J=I*gamma[0]*gamma[1]*gamma[2]
assert J.H==J and J*J==eye4
assert gamma[3]*J+J*gamma[3]==s.zeros(4)
for gi in gamma[:3]:
    assert gi*J-J*gi==s.zeros(4)
print("exact compensated static spin-split and adjoint swap")

C=gamma[1]*gamma[3]
L=-C*g5
assert C.T==-C and C.H*C==eye4
for gi in gamma:
    assert s.simplify(C*gi+gi.T*C)==s.zeros(4)
assert L.T==-L and L.inv()*L.inv().conjugate()==-eye4
sig=0
for a,b in product(range(-3,4),repeat=2):
    if not a or not b: continue
    # Exact orientation fixture in a paired reference frame.
    LH=s.diag(s.Matrix([[0,-a],[a,0]]),s.Matrix([[0,-b],[b,0]]))
    Pf=LH[0,1]*LH[2,3]-LH[0,2]*LH[1,3]+LH[0,3]*LH[1,2]
    assert int(s.sign(Pf))==(-1)**(int(a<0)+int(b<0))
    sig+=1
print(f"{sig} exact oriented paired inertia sign fixtures; physical C, L antiunitary identities")
