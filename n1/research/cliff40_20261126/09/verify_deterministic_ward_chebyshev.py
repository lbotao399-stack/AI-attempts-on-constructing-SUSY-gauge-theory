#!/usr/bin/env python3
"""Exact finite rational Chebyshev grouping and ordered inverse controls."""
import sympy as s
from random import Random
rng=Random(27271); t=s.symbols('t'); count=0
for _ in range(50):
    g=s.Rational(rng.randrange(1,10),10); q=(10-g)/(10+g); z=(100+g*g-2*t)/(100-g*g); z0=z.subs(t,0)
    n=rng.randrange(1,5)
    T=s.chebyshevt(n,z); den=s.chebyshevt(n,z0)
    assert den==(q**n+q**(-n))/2 and den>0
    P=s.Poly(T/den,t); R=s.div(s.Poly(1,t)-P,s.Poly(t,t));assert R[1].is_zero
    R=R[0]; assert P.eval(0)==1 and R.degree()<=n-1
    # Ordered finite inverse fixture; not a numerical physical gap evaluation.
    M=s.Matrix([[2,s.Rational(rng.randrange(-3,4),5)],[s.Rational(rng.randrange(-3,4),5),3]]);H=M.T*M
    def ev(poly):return sum((coef*(H**mon[0]) for mon,coef in poly.terms()),s.zeros(2))
    Q=ev(P); S=ev(R)*M.T
    assert H*ev(R)==s.eye(2)-Q
    assert S==(s.eye(2)-Q)*M.inv()
    assert (s.eye(2)-Q).inv()*S==M.inv()
    count+=1
print(f'PASS exact Chebyshev denominator/polynomial/ordered inverse {count}')
