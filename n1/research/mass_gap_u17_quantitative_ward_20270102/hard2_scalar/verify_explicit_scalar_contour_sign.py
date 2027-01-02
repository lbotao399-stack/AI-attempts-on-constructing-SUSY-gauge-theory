"""Diagonal original contour sign check; analytic sign follows from Cauchy."""
import mpmath as m
from fractions import Fraction as F
m.mp.dps=65
for lo,hi in [(F(1,5),F(2)),(F(2),F(3)),(F(1,10),F(5)),(F(3,2),F(7,2))]:
    lo=m.mpf(lo.numerator)/lo.denominator;hi=m.mpf(hi.numerator)/hi.denominator
    c=(lo+hi)/2;r=hi/2
    for k in range(11):
        mu=lo+(hi-lo)*k/10
        # Actual speed equals d(zeta)/(2*pi*i*dt); opposite resolvent.
        def f(t):
            v=r*m.exp(2*m.pi*m.j*t);z=c+v
            return -m.log(z)*v/(2*(mu-z))
        out=m.quad(f,[0,F(1,4),F(1,2),F(3,4),1])
        assert abs(out-m.log(mu)/2)<m.mpf('1e-45'),(lo,hi,mu,out)
# Exact quadratic ledger: the wrong sign leaves 2*Log regardless uf.
for I in (F(0),F(1,5),F(-2,7)):
    for Log in (F(1,2),F(-3,5),F(3,11)):
        for uf in (F(1,3),F(-7,4)):
            J=F(1,2); Scl=J
            assert (I+Log-uf*J)+Log+uf*Scl-I==2*Log
            assert (I-Log-uf*J)+Log+uf*Scl-I==0
print('PASS 44 original diagonal Cauchy contour signs; 18 exact stationary scalar sign ledgers')
