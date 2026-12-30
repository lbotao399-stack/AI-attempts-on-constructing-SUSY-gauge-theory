import sympy as s
from fractions import Fraction as Q
from itertools import product
N=0
t=s.symbols("t",real=True)
u=s.symbols("u",real=True)
for h in [Q(i,j) for i,j in product(range(7),range(1,5))]:
    H=s.Rational(h.numerator,h.denominator); R=1/(1+H)
    ph=R*s.exp(s.I*H*t)
    assert s.simplify(R*s.diff(ph,t)-s.I*(1-R)*ph)==0
    if H==0:
        integ=R*t
    else:
        integ=R*(s.exp(s.I*H*t)-1)/(s.I*H)
    assert s.simplify(s.diff(integ,t)-ph)==0
    assert s.simplify(R*(ph-R)-s.I*(1-R)*integ)==0
    assert s.simplify(s.diff(ph/R,t).subs(t,0)-s.I*H)==0
    N+=4
    # evaluate both signs exactly at 0, ±1, ±π
    for tt in [0,1,-1,s.pi,-s.pi]:
        assert s.simplify((R*(ph-R)-s.I*(1-R)*integ).subs(t,tt))==0
        N+=1
    # derivative converse algebra: v=iHx => R(x−iv)=x
    for x in [1,2+s.I,-1-2*s.I]:
        v=s.I*H*x
        assert s.simplify(R*(x-s.I*v)-x)==0
        N+=1
# sign mutations and omission of the R factor.
H=s.Integer(2); R=1/(1+H); ph=R*s.exp(s.I*H*t)
assert s.simplify(s.diff(ph/R,t).subs(t,0)+s.I*H)!=0
assert s.simplify(s.diff(ph,t).subs(t,0)-s.I*H)!=0
print(f'PASS: {N} exact oriented FTC/derivative/domain identities; 2 mutations rejected')
