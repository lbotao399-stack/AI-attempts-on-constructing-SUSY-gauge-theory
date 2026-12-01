"""Exact controls of original shift/mark quotient and conditional branch jets."""
from fractions import Fraction as Q
import sympy as s
x,m,t,p=s.symbols("x m t p",real=True)
K=s.exp(x)
Z=(1+m*m)*s.exp(-K)+2*s.exp(-3*K)
U=K*((1+m)**2*s.exp(-K)+m*s.exp(-3*K))
C=U/Z
formula=(s.diff(U,x,m)/Z-(s.diff(U,x)*s.diff(Z,m)+s.diff(U,m)*s.diff(Z,x)+U*s.diff(Z,x,m))/Z**2
         +2*U*s.diff(Z,x)*s.diff(Z,m)/Z**3)
assert s.simplify(s.diff(C,x,m)-formula)==0
assert Q(4*203,20)+Q(2,400)==Q(8121,200)<41
assert 7737-41==7696
assert 2*1+620==622 and 9*21==189
# An analytic, fixed-sign toy branch r(t)=t+t²; actual supplier is not assumed.
r=t+t*t
B=2*t+3*m+m*m
G=B.subs(m,r)
jet=(s.diff(r,t,2)*s.diff(G,t)-s.diff(r,t)*s.diff(G,t,2))/s.diff(G,t)**3
assert (s.diff(r,t)/s.diff(G,t)).subs(t,0)==Q(1,5)
assert jet.subs(t,0)==Q(2,125)
# Even parameter-dependent common normalization cancels implicit second jet.
H=(m-r)*(1+t+m)
rp=s.diff(r,t); rpp=s.diff(r,t,2)
expr=-(s.diff(H,t,2)+2*s.diff(H,t,m)*rp+s.diff(H,m,2)*rp**2)/s.diff(H,m)
assert s.simplify(expr.subs(m,r)-rpp)==0
rho=Q(1,10); eps=Q(1,100); freq=200
assert eps*(1+rho)<rho and 1-eps>0 and 1-eps*freq<0
print("PASS: exact mixed normalized quotient, cutoff determinant reserve, second-order output branch and value-only false-positive control")
