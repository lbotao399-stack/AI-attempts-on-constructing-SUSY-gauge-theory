"""Direct Wilson determinants, spin traces, and a rational massless mode-sum enclosure."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial, isqrt

import sympy as sp


def gamma_matrices():
    eye = sp.eye(2)
    pauli = (sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1))
    return (sp.kronecker_product(pauli[2], eye),
            *(sp.kronecker_product(pauli[0], s) for s in pauli))


def schur_tests():
    gamma0, gamma1, gamma2, gamma3 = gamma_matrices()
    eye = sp.eye(4)
    c, s = sp.Rational(4, 5), sp.Rational(3, 5)
    # Rational spatial phases make the original temporal Wilson matrix exact.
    for n, separation in ((5, 1), (6, 2), (7, 3)):
        shift = sp.zeros(n)
        for j in range(n-1):
            shift[j, j+1] = 1
        shift[-1, 0] = -1
        a = 1 - sp.Rational(1, 2592)
        spatial = (a+2-2*c)*eye + sp.I*s*(gamma1+gamma2)
        wilson = (sp.kronecker_product(sp.eye(n), spatial)
                  - sp.kronecker_product(shift, (eye-gamma0)/2)
                  - sp.kronecker_product(shift.T, (eye+gamma0)/2))
        green = wilson.inv(method="DM")
        where = [0, separation]
        slices = [list(range(4*j, 4*j+4)) for j in where]
        local = green.extract(slices[0], slices[0])
        assert green.extract(slices[1], slices[1]) == local
        forward = green.extract(slices[1], slices[0])
        backward = green.extract(slices[0], slices[1])
        free = wilson.det(method="domain-ge")
        pulse_cos, pulse_sin = sp.Rational(24, 25), sp.Rational(7, 25)

        def insertion(sign):
            return ((c-c*pulse_cos+sign*s*pulse_sin)*eye
                    + sp.I*(s*pulse_cos+sign*c*pulse_sin-s)*gamma1)

        for first, second in product((-1, 1), repeat=2):
            v1, v2 = insertion(first), insertion(second)
            updated = wilson.as_mutable()
            for j, v in zip(where, (v1, v2)):
                updated[4*j:4*j+4, 4*j:4*j+4] += v
            h1, h2 = eye+local*v1, eye+local*v2
            connected = eye - forward*v1*h1.inv()*backward*v2*h2.inv()
            reduced = h1.det()*h2.det()*connected.det(method="domain-ge")
            assert sp.cancel(updated.det(method="domain-ge") - free*reduced) == 0
    mu, x, y, z = sp.symbols("mu x y z", real=True)
    numerator = mu*eye-sp.I*(x*gamma1+y*gamma2+z*gamma3)
    assert sp.expand((numerator*gamma1*numerator*gamma1).trace()
                     -4*(mu**2-x**2+y**2+z**2)) == 0
    assert (gamma0*gamma1*(-gamma0)*gamma1).trace() == 4
    assert (numerator*gamma1*gamma0*gamma1).trace() == 0


# Fixed-point rational interval arithmetic for nonnegative endpoints.
scale = 10**24
one = (scale, scale)


def upwards(n, d):
    return -(-n // d)


def enclose(lower, upper):
    return (lower.numerator*scale//lower.denominator,
            upwards(upper.numerator*scale, upper.denominator))


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def times(x, y):
    return x[0]*y[0]//scale, upwards(x[1]*y[1], scale)


def divide(x, y):
    assert y[0] > 0
    return x[0]*scale//y[1], upwards(x[1]*scale, y[0])


def pi_interval():
    def atan(reciprocal):
        u = Fraction(1, reciprocal)
        lower = sum((-1)**i*u**(2*i+1)/(2*i+1) for i in range(32))
        return lower, lower+u**65/65
    a, b = atan(5)
    c, d = atan(239)
    return enclose(16*a-4*d, 16*b-4*c)


def exp_negative(value):
    # Bound exp(v/64) by Taylor with positive tail, invert and square six times.
    lower, upper = (Fraction(endpoint, 64*scale) for endpoint in value)
    assert upper <= 1
    polynomial = lambda z: sum(z**i/factorial(i) for i in range(21))
    interval = enclose(polynomial(lower), polynomial(upper)+2*upper**21/factorial(21))
    inverse = divide(one, interval)
    for _ in range(6):
        inverse = times(inverse, inverse)
    return inverse


def massless_sum():
    pi = pi_interval()
    cutoff = 12
    shells = Counter(x*x+y*y+z*z for x, y, z in product(range(-cutoff, cutoff+1),
                                                         repeat=3))
    total = (0, 0)
    for norm2, count in sorted(shells.items()):
        root = isqrt(norm2*scale**2)
        exponent = times(divide((2*scale, 2*scale), (3*scale, 3*scale)), pi)
        x = exp_negative(times(exponent, (root, root+int(root**2 != norm2*scale**2))))
        x2, x3 = times(x,x), times(times(x,x),x)
        den = plus(one, x3)
        term = divide(times(x2, plus(one, plus(x, x2))), times(den, den))
        total = plus(total, (count*term[0], count*term[1]))
    # Each omitted maximum-norm shell has 24r²+2 terms, each <=3*50^(-r).
    assert sum(Fraction(4**i, factorial(i)) for i in range(9)) > 50
    first = cutoff+1
    ratio = Fraction((first+1)**2, 50*first**2)
    tail = 3*Fraction(24*first**2+2, 50**first)/(1-ratio)
    result = times(plus(total, enclose(Fraction(0), tail)),
                   divide(times(pi,pi), (96*scale, 96*scale)))
    unit = scale//10**15
    lo, hi = result[0]//unit, upwards(result[1], unit)
    assert hi-lo <= 2
    print(f"{lo}/10^15 < massless response < {hi}/10^15 ({sum(shells.values())} modes plus tail)")


if __name__ == "__main__":
    schur_tests()
    massless_sum()
    print("12 direct antiperiodic Wilson determinants and three charged-spin traces passed.")
