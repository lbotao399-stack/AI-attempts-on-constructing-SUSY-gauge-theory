#!/usr/bin/env python3
"""Exact finite replay of short-arc clearing, actual clover rebasing, and a capacity datum."""
from fractions import Fraction as F
import sympy as s
from itertools import product

x,tau=s.symbols('x tau',real=True)
I=s.I
clear=0
for d in range(1,12):
    for k in range(-d,d+1):
        A=(1+I*tau*x)**(2*k) if k>=0 else (1-I*tau*x)**(-2*k)
        Q=s.Poly(s.expand(A*(1+(tau*x)**2)**(d-abs(k))),x)
        assert Q.degree()<=2*d
        clear+=1

z=s.symbols('z',nonzero=True)
X=s.diag(z,1/z)
def U(t,axis):
    a=(1-t*t)/(1+t*t)
    b=2*t/(1+t*t)
    M=(s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1))[axis]
    return a*s.eye(2)+I*b*M
def expr(A):
    return A.applyfunc(s.expand)
def antis(A):
    return expr(A-A.inv())
def band(A,d):
    for a in expr(A):
        for term in s.Add.make_args(a):
            assert abs(term.as_powers_dict().get(z,0))<=d

clover=0
for ax,bt,k in product(range(3),(s.Rational(1,3),s.Rational(2,5)),(1,-1)):
    E=X*U(bt,ax)
    W=U(s.Rational(2,7),(ax+1)%3)*U(s.Rational(-1,5),(ax+2)%3)
    if k>0:
        Cx=E*W
        Cy=W*E
    else:
        Cx=W*E.inv()
        Cy=E.inv()*W
    Px=antis(Cx)
    Py=antis(Cy)
    assert expr(E*Py*E.inv()-Px)==s.zeros(2)
    band(Px,1)
    distinct=antis(W)
    transported=expr(E*distinct*E.inv())
    band(transported,2)
    axis_test=s.trace(s.diag(1,-1)*transported)
    assert not axis_test.has(z)
    band(expr(Px+transported),2)
    clover+=1

cells=0
for k in range(1,100):
    delta=F(1,2**k)
    En=F(0)
    for n in range(k):
        a=delta*2**n
        b=2*a
        q=F(1,k)/(b-a)
        En+=(b*b-a*a)*q*q/2
        cells+=1
    assert En==F(3,2*k)
print(f"{clear} exact Cayley degree tests; {clover} actual SU(2) face transport/axis tests")
print(f"{cells} exact dyadic capacity cells; per positive side energy 3/(2k)")

splices=0
for n in range(1,11):
    for mid in product((-1,1), repeat=n-1):
        route=(1,*mid,-1)
        assert any(a==1 and b==-1 for a,b in zip(route,route[1:]))
        splices+=1
print(f"{splices} exact finite sign splices")
