"""Exact power-series, spherical and radial checks for the true source filter."""

from math import factorial

import sympy as sp


def through(value, r, degree):
    return sp.expand(sp.series(value,r,0,degree+1).removeO())


def main():
    r,s4,kappa,dm,h,z = sp.symbols("r s4 kappa dm h z", nonzero=True)
    ep = r+(sp.Rational(1,8)-s4/24)*r**3
    total = r+kappa*r**2-(1+s4)*r**3/24
    y = through(1-sp.exp(-total),r,3)
    norm = 2*h*(1+dm*r**2)
    ratios = [ep/norm, (r**2-s4*r**4/3)/(norm*ep)]
    cubic = [sp.Rational(1,2)-dm-kappa+2*kappa**2,
             sp.Rational(1,10)-dm-kappa+2*kappa**2]
    expected = [-z, -(s4-sp.Rational(3,5))/4-z]
    for projection in range(2):
        polynomial = (y+(sp.Rational(1,2)-kappa)*y**2+(cubic[projection]+z)*y**3)/(2*h)
        actual = through(2*h*(ratios[projection]-polynomial),r,3)
        assert sp.simplify(actual-expected[projection]*r**3)==0

    a = sp.symbols("a", positive=True)
    h0,cosh0 = (a-1/a)/2,(a+1/a)/2
    spatial = a + r**2/2
    energy_curvature = sp.simplify(through((1+spatial**2+r**2)/(2*spatial),r,2).coeff(r,2)/h0)
    assert sp.simplify(energy_curvature-(a**2+2*a-1)/(4*a**2*h0))==0
    assert sp.simplify(cosh0-h0-1/a)==0
    s4_mean = sp.Rational(3,5)
    s4_square = sp.Rational(1,3)+6*sp.factorial2(3)**2/sp.factorial2(9)
    variance = s4_square-s4_mean**2
    transverse = (sp.Rational(3,7)-s4_square)/2
    moment = sp.Rational(factorial(9),factorial(3))
    assert (variance,transverse)==(sp.Rational(16,525),sp.Rational(2,105))
    assert (moment*transverse/64,moment*(transverse+variance)/64)==(18,sp.Rational(234,5))
    print("Both cubic filters, massive dispersion curvature and residual constants 18 and 234/5 passed.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    main()
