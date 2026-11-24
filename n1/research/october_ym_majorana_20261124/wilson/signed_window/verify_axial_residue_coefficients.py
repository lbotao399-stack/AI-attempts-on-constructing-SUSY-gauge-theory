"""Exact transverse Fourier moments after integrating one Wilson momentum."""

from fractions import Fraction
from math import factorial, prod

from sympy import Poly, symbols


def moment(polynomial, inverse_radius, displacement):
    """Integral of polynomial(k) exp(-|k| + i d k1)/|k|^j divided by pi."""
    power = 1 if inverse_radius else 2
    prefactor = 4 if inverse_radius else 8
    denominator = 1 + displacement**2
    result = Fraction()
    for exponents, weight in Poly(polynomial, *k).terms():
        a, b, c = (index // 2 for index in exponents)
        assert exponents == (2*a, 2*b, 2*c)
        coefficient = Fraction()
        for u in range(a + 1):
            singles = 2*(a-u)
            n = singles + u + b + c
            numerator = ((-1)**n * (2*displacement)**singles
                         * factorial(power+n-1))
            divisor = (denominator**(power+n) * factorial(power-1)
                       * prod(map(factorial, (singles, u, b, c))))
            coefficient += Fraction(numerator, divisor)
        derivative = (-1)**(a+b+c) * prod(map(factorial, exponents))
        result += Fraction(weight) * prefactor * derivative * coefficient
    return result


k = symbols("k1:4")
squared = sum(t**2 for t in k)
quartic = sum(t**4 for t in k)
sextic = sum(t**6 for t in k)
fourth = (squared**2+quartic)/8
sixth = -(sextic+4*squared*quartic+3*squared**3)/48

for displacement in (0, 1):
    normalization = moment(1, False, displacement)
    leading = moment(fourth, False, displacement)/normalization
    correction = (moment(sixth-fourth*squared/2, False, displacement)
                  + moment(fourth*(squared**2+quartic)/6, True, displacement))
    correction /= normalization
    if displacement == 0:
        assert leading == 72
    else:
        assert leading == 0 and correction == 306
    print(f"displacement (R,{displacement}R,0,0): W leading {leading}, "
          f"next numerator coefficient {correction}")
