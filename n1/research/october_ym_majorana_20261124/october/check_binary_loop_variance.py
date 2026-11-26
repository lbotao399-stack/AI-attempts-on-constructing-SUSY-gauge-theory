"""Rational enclosures for the sharp binary-input four-link translation variance."""
from fractions import Fraction as F
from math import factorial
import sympy as sp
from check_link_overlap import bessel_interval

x, y = sp.symbols("x y")


def disk_mean(poly):
    """Uniform Haar S³ projected on two real coordinates has uniform disk area."""
    total = 0
    for (i, j), coefficient in poly.terms():
        if i % 2 or j % 2:
            continue
        a, b = i//2, j//2
        total += coefficient*sp.Rational(factorial(i)*factorial(j),
            4**(a+b)*factorial(a)*factorial(b)*factorial(a+b+1))
    return total


def check(adjoint):
    z = F(183, 50)
    one_lo, one_hi = bessel_interval(1, z)
    coefficients = {}
    error = 0
    for d in range(2, 8):
        if adjoint and d % 2 == 0:
            continue
        lo, hi = bessel_interval(d, z)
        lo, hi = d*(lo/one_hi)**4, d*(hi/one_lo)**4
        coefficients[d] = F((lo*10**13).__floor__(),10**13)
        error += d*(hi-coefficients[d])
    d = 8
    ratio = F(d+1,d)**2 * (z/(2*(d+1)))**4
    error += d*d*(bessel_interval(d,z)[1]/one_lo)**4/(1-ratio)
    assert error < F(1,10**9)
    # Bound (f+g)/2 - 1 and (f-g)/2 in Haar supremum norm.
    assert error+sum(d*c for d,c in coefficients.items() if d%2) < F(1,10)
    assert error+sum(d*c for d,c in coefficients.items()) < 1
    first = sum(c*sp.chebyshevu(d-1,x) for d,c in coefficients.items())
    other = first.subs(x,y if adjoint else -x)
    centered = sp.Poly((first+other)/2,x,y, domain=sp.QQ)
    difference = sp.Poly((first-other)/2,x,y, domain=sp.QQ)
    term = difference**2
    value = 0
    for j in range(9):
        value += disk_mean(term)
        if j < 8:
            term *= -centered
    # True and rounded rows differ by 'error'; both denominators exceed 9/10.
    approximation = 4*error + F(10,9)*F(1,10)**9
    scale = 10**6
    lower, upper = value-approximation, value+approximation
    unit = int(sp.floor(lower*scale))
    assert lower*scale > unit and upper*scale < unit+1
    return unit


if __name__ == "__main__":
    for adjoint in (False, True):
        value = check(adjoint)
        print(f"adjoint={adjoint}, sharp four-link variance in ({value},{value+1})/1000000")
