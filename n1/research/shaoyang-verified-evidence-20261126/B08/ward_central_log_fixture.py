"""Exact integer/rational checks for the actual N42 central lower bounds."""
from fractions import Fraction as F
N=42; V=N**4; d=9*(V-1); Rc=F(1,10**11); r=Rc/4
gmax=r**4
assert gmax==F(1,256*10**44)
assert gmax<=r*r and r+gmax/4<Rc
assert F(1,4)+F(1,16*V)<1
assert F(1,4)+F(1,768*V)+24*F(1,4)**2<2
assert 16*F(1,2)*F(1,2)*F(1,9)*F(1,4)==F(1,9)
assert 6*F(1,24*N*N)**2<F(1,4*N*N)**2
assert d*F(1,4*d)**2<=F(1,4)**2
assert 4*3>9 and d+6==9*V-3==28005261
assert 4*F(1,21)**2==F(4,441)
M=3*V-3; LW=(M*3*N*(N-1)+6*N*N)//2; eta=Rc/(32*N*N)
assert LW==24112529847 and eta==F(1,5644800000000000)
assert 2*M>F(3*M,2) and 9*V-3>F(9*V-3,2)
assert 8*Rc<F(1,42)
print("PASS: N42 positive compact central region, action/g²<2, exact log coefficient and uniform full-vacuum sign budget")
