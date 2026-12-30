"""Exact algebra checks for radial source grading and ordered reading correction.
No analytic RG, cutoff transport or interacting integration certified."""
import sympy as s
from itertools import product
g,A=s.symbols('g A', real=True)
a,b,Z=s.symbols('a b Z', real=True)
D=1+a*g+b*g*g
L=-s.log(D)/2-Z*Z/(2*D)
L1=s.diff(L,g).subs(g,0)
L2=s.diff(L,g,2).subs(g,0)
assert s.expand(L1-(-a/2+Z**2*a/2))==0
assert s.expand(L2-(-(2*b-a*a)/2+Z**2*(2*b-2*a*a)/2))==0
rho=s.exp(L-L.subs(g,0))
assert s.simplify(s.diff(rho,g,2).subs(g,0)-L2-L1*L1)==0
# Noncommuting reading correction: exact identity with rectangular column maps.
P=s.Matrix([[1,0,0],[0,1,0]])
I=s.eye(3)
checks=0
for j,k in product(range(-3,4),repeat=2):
    Bm=s.Matrix([[2,1],[1,1+j*j],[k,2-k]])
    Ba=Bm+s.Matrix([[s.Rational(1,7),s.Rational(j,9)],[s.Rational(k,11),s.Rational(1,5)],[s.Rational(j*k,3),s.Rational(2,13)]])
    Mm=P*Bm; Ma=P*Ba
    if Ma.det()==0 or Mm.det()==0:continue
    Dm=Bm*Mm.inv();Da=Ba*Ma.inv()
    assert P*Da==s.eye(2) and P*Dm==s.eye(2)
    assert Da-Dm==(I-Dm*P)*(Ba-Bm)*Ma.inv()
    checks+=1
# Exact Gaussian moments of polynomial expansions; use only formal Taylor.
def exp_gauss(p):
    p=s.Poly(s.expand(p),A)
    return s.expand(sum(c*(s.factorial2(n[0]-1) if n[0]>0 else 1) for n,c in p.terms() if n[0]%2==0))
def series(e,n=4):return s.series(e,g,0,n).removeO().expand()
den=exp_gauss(1+g*A+g**2*A*A/2+g**3*A**3/6)
num=exp_gauss(g*A*(1+g*A+g**2*A*A/2))
assert series(num/den)==g**2
# Scalar activity excluded from a weak expansion: bounded magnitude g² is not a sufficient bound.
# Let h(g) be an undetermined bounded scalar; treat h as an independent parameter.
h=s.symbols('h',real=True)
V=g**2*h*(A*A-1)
num=exp_gauss(A*A*(1+V))
den=exp_gauss(1+V)
assert s.expand(num-den)==2*g*g*h
assert den==1
print("PASS",checks,"ordered reading identities; Gaussian density derivatives, conditional odd contraction, and scalar counterexample.")
