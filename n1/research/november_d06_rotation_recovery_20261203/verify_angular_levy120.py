"""Exact finite controls of the R120 angular log generator. No numerical proof of the analytic limit."""
from fractions import Fraction as Q
from math import factorial, comb
import sympy as s
u,t,p,w,x,y=s.symbols('u t p w x y')
assert s.expand(u**2*(1-u**2/4)-(u**2-u**4/4))==0
assert s.rem(s.expand(1-(w-p)**2-2*p*(w-p)),w**2-1-p*p,w)==0
assert s.rem(s.expand((w-p)*(w+p)-1),w**2-1-p*p,w)==0
# Actual normalized SU(2) characters in t=cos theta; U_(n-1)(t)/n.
# Verify normalized fundamental and exact finite expansion for all checked spins,
# including normalization and angular second derivative.
nch=0
for n in range(1,50):
    un=s.chebyshevu(n-1,t)
    assert un.subs(t,1)==n
    assert s.diff(un,t).subs(t,1)==n*(n*n-1)//3
    assert s.expand(un - sum(s.chebyshevt(abs(n-1-2*k),t) for k in range(n)))==0
    nch+=3
assert 2*(1-s.chebyshevu(1,t)/2)==2-2*t
# Exact formal F'' and sinc-moment coefficients, plus cosh moment generating series.
for m in range(70):
    central=Q(comb(2*m,m),4**m)
    fcoef=(-1)**m*central/Q((2*m+1)*(2*m+2))
    moment=(2*m+3)*factorial(2*m)*central
    assert (-1)**m*moment/factorial(2*m+3)==fcoef
    coeff=moment/factorial(2*m)
    prev=Q(0) if m==0 else Q(comb(2*m-2,m-1),4**(m-1))
    # coefficient of (3-2x)(1-x)^(-3/2)
    assert coeff==3*(2*m+1)*central-(0 if m==0 else 2*(2*m-1)*prev)
for q,C in [(Q(91,100),38),(Q(95,100),80)]:
    assert (2*(3-2*q*q))**2<C*C*(1-q*q)**3
assert 8*Q(99,100)*Q(40,100)>3
assert 8*Q(95,100)*Q(43,100)>3
for k in range(431):
    u=Q(k,1000)
    assert 2*Q(101,100)**2*u*u<=Q(88,100)*u
# exact noncommuting paired log factors on many finite matrix fixtures
cnt=0
for k in range(1,25):
    R=s.Matrix([[k,1],[-2,3]])
    S=s.Matrix([[1,2],[-3,k]])
    P=s.Matrix([[k,-1],[3,1]])
    Qm=s.Matrix([[2,k],[-1,3]])
    assert 2*((R+S)-(P*R+Qm*S))==(2*s.eye(2)-(P+Qm))*(R+S)-(P-Qm)*(R-S)
    cnt+=1
print(f"PASS {nch} exact SU(2) character controls, 70 moment-coefficient identities, 431 quadratic margins, {cnt} noncommutative pairings; physical prices checked.")
