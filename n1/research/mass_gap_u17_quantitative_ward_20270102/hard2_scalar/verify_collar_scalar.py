#!/usr/bin/env python3
"""Numerical independent radial-coordinate consistency of exact c1 and κ formulas.
The pressure proof uses the analytic integral identity, not numerical values.
"""
import mpmath as mp
mp.mp.dps=80
d=mp.mpf(1)/2000
grid=[mp.mpf(x) for x in ('0','.25','.5','.75','.9','.99','1')]

def e(u): return mp.exp(-2/(1-u*u)) if u<1 else mp.mpf(0)
A=mp.quad(lambda u:e(u)*u*u*mp.sqrt(1-d*d*u*u/4),grid)
B=mp.quad(lambda u:e(u)*u**4*(1-d*d*u*u/4)**mp.mpf('1.5')/(1-u*u)**4 if u<1 else 0,grid)
c1=2/mp.pi*d**3*A
kappa=2/(3*d*d)*B/A
# Independent angular form f(θ), r(θ)=2sin(θ/2).
thmax=2*mp.asin(d/2)
def ftheta2(t):
    u=2*mp.sin(t/2)/d
    return e(u)
def gradtheta2(t):
    r=2*mp.sin(t/2); u=r/d
    if u>=1: return mp.mpf(0)
    fac=2*r*mp.cos(t/2)/(d*d*(1-u*u)**2)
    return fac*fac*e(u)
C=2/mp.pi*mp.quad(lambda s:ftheta2(thmax*s)*mp.sin(thmax*s)**2*thmax,grid)
G=2/mp.pi*mp.quad(lambda s:gradtheta2(thmax*s)*mp.sin(thmax*s)**2*thmax,grid)
K=G/(6*C)
assert abs(C/c1-1)<mp.mpf('1e-65')
assert abs(K/kappa-1)<mp.mpf('1e-65')
print('PASS two independent radial coordinates agree to relative 1e-65 (numerical check only)')
print('c1 =',mp.nstr(c1,40))
print('κ =',mp.nstr(kappa,40))
print('2κ =',mp.nstr(2*kappa,40))
