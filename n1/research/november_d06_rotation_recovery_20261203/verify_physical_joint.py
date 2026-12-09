#!/usr/bin/env python3
"""Exact checks of phase space for D06 complete local mass joint law."""
import sympy as S
pi=S.pi
s,k,g,b,v,u=S.symbols('s k g b v u',positive=True)
j=3*(s*s-k*k)/(16*pi**2)
assert S.simplify(S.integrate(j,(s,k,g))-(g**3-3*g*k*k+2*k**3)/(16*pi**2))==0
marg=S.integrate(j*(4*pi*k*k)/(2*pi)**3,(k,0,s))
assert S.simplify(marg-s**5/(80*pi**4))==0
assert S.simplify(S.integrate(marg,(s,0,b))-b**6/(480*pi**4))==0
speed=S.factor((j*(4*pi*k*k)/(2*pi)**3).subs(k,s*v)*s/marg)
assert S.expand(speed-S.Rational(15,2)*v**2*(1-v**2))==0
assert S.integrate(speed,(v,0,1))==1
v2=S.integrate(speed*v**2,(v,0,1))
assert v2==S.Rational(3,7)
print('exact phase-space threshold, local marginal, cone speed normalization and <v²>=3/7: PASS')
