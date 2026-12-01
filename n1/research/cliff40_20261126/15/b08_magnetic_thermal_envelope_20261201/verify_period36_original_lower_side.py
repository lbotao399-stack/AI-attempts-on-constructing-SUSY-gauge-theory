#!/usr/bin/env python3
"""Exact rational interval replay of the complete N=36 ordered Ward rows.

Uses Python integers only. All spatial modes and both thermal images are
included. Elementary functions have rigorous rational series remainders.
The scientific statement is the fixed-period g -> 0 limit, not beta=4 log N.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt, factorial
import json

BITS = 180
SCALE = 1 << BITS


def ceil_div(a, b):
    return -((-a) // b)


class Ball:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        if self.lo > self.hi:
            raise ArithmeticError("reversed interval")

    @staticmethod
    def rational(value):
        value = Fraction(value)
        return Ball(value.numerator * SCALE // value.denominator,
                    ceil_div(value.numerator * SCALE, value.denominator))

    def __add__(self, other):
        other = coerce(other)
        return Ball(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Ball(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-coerce(other))

    def __rsub__(self, other):
        return coerce(other) - self

    def __mul__(self, other):
        other = coerce(other)
        corners = (self.lo * other.lo, self.lo * other.hi,
                   self.hi * other.lo, self.hi * other.hi)
        return Ball(min(corners) // SCALE, ceil_div(max(corners), SCALE))

    __rmul__ = __mul__

    def reciprocal(self):
        if self.lo <= 0 <= self.hi:
            raise ArithmeticError("division through zero")
        return Ball((SCALE * SCALE) // self.hi,
                    ceil_div(SCALE * SCALE, self.lo))

    def __truediv__(self, other):
        return self * coerce(other).reciprocal()

    def __rtruediv__(self, other):
        return coerce(other) / self

    def __pow__(self, power):
        if power < 0:
            return self.reciprocal() ** (-power)
        result, current = coerce(1), self
        while power:
            if power & 1:
                result = result * current
            current = current * current
            power >>= 1
        return result

    def sqrt(self):
        if self.lo < 0:
            raise ArithmeticError("negative square root argument")
        upper = isqrt(self.hi * SCALE)
        return Ball(isqrt(self.lo * SCALE),
                    upper + (upper * upper != self.hi * SCALE))

    def positive(self):
        return self.lo > 0

    def enclosed_by(self, lower, upper):
        return Fraction(self.lo, SCALE) > lower and Fraction(self.hi, SCALE) < upper

    def rational_endpoints(self):
        return {"lower": str(Fraction(self.lo, SCALE)),
                "upper": str(Fraction(self.hi, SCALE))}

    def decimal_enclosure(self, places=35):
        unit = 10 ** places
        lo = self.lo * unit // SCALE
        hi = ceil_div(self.hi * unit, SCALE)
        return {"lower_numerator": lo, "upper_numerator": hi,
                "denominator": unit}


def coerce(value):
    return value if isinstance(value, Ball) else Ball.rational(value)


def arctan_inverse_bounds(denominator, terms):
    total = sum(((-1) ** j * Fraction(1, (2*j+1)*denominator**(2*j+1))
                 for j in range(terms)), Fraction())
    remainder = Fraction(1, (2*terms+1)*denominator**(2*terms+1))
    if terms % 2 == 0:
        return total, total + remainder
    return total - remainder, total


def pi_interval():
    a_lo, a_hi = arctan_inverse_bounds(5, 160)
    b_lo, b_hi = arctan_inverse_bounds(239, 60)
    lower = 16*a_lo - 4*b_hi
    upper = 16*a_hi - 4*b_lo
    assert upper-lower < Fraction(1, 1 << (BITS+16))
    assert Fraction(3) < lower < upper < Fraction(22, 7)
    return Ball(lower.numerator*SCALE//lower.denominator,
                ceil_div(upper.numerator*SCALE, upper.denominator))


def cosine_interval(angle):
    # Full elementary-function series, with a proved remainder, rather than a
    # truncation of the physical momentum or source sum.
    term, total = coerce(1), coerce(1)
    square = angle * angle
    for j in range(1, 121):
        term = -term * square / ((2*j-1)*(2*j))
        total = total + term
    # Taylor remainder through degree 240; |angle| < 22/7.
    error = Fraction(22, 7)**241 / factorial(241)
    error_ticks = ceil_div(error.numerator*SCALE, error.denominator)
    return Ball(total.lo-error_ticks, total.hi+error_ticks)


def complete_rows(period, mass):
    t = period // 3
    pi = pi_interval()
    cosine = [cosine_interval(pi*Fraction(2*j, period))
              for j in range(period//2+1)]
    cosine[0] = coerce(1)
    if period % 2 == 0:
        cosine[-1] = coerce(-1)
    # Enumerate every original signed grid point, then use exact permutation
    # and reflection symmetry only to avoid recomputing identical values.
    counts = Counter(tuple(sorted(min(j, period-j) for j in labels))
                     for labels in product(range(period), repeat=3))
    assert sum(counts.values()) == period**3
    assert counts.pop((0, 0, 0)) == 1
    at_times = {}
    for l in (t-1, t, t+1):
        b = 1+mass
        forward, backward = b**(period-l-1), b**(l-1)
        temporal = (forward+backward)/(2*(b**period+1))
        scalar = (forward-backward)/(2*(b**period+1))
        # c1,c2,T1,T2,S1,S2, including the complete compact harmonic mode.
        at_times[l] = [coerce(Fraction(12, period**4))*x for x in
                      (-scalar, 3*temporal, 2*temporal, -2*scalar,
                       -temporal, 3*scalar)]
    for labels, multiplicity in sorted(counts.items()):
        defects = [1-cosine[j] for j in labels]
        half_squares = [(1+cosine[j])/2 for j in labels]
        sine_squares = [d*(2-d) for d in defects]
        w = sum(defects)
        b = 1+mass+w
        cosh_b = 1+w
        sinh_b = (w*(2+w)).sqrt()
        cosh_f = (b*b+1+sum(sine_squares))/(2*b)
        sinh_f = (cosh_f*cosh_f-1).sqrt()
        q_b = 1/(cosh_b+sinh_b)
        q_f = 1/(cosh_f+sinh_f)
        electric = (w+2)*sum(half_squares[i]*defects[j]
                             for i in range(3) for j in range(3) if i != j)
        magnetic = sum(sine_squares[i]*half_squares[j]
                       for i in range(3) for j in range(3) if i != j)
        weight = Fraction(12*multiplicity, period**3)
        for l in (t-1, t, t+1):
            boson_near, boson_far = q_b**l, q_b**(period-l)
            boson_denominator = 2*sinh_b*(1-q_b**period)
            G_plus = (boson_near+boson_far)/boson_denominator
            G_minus = (boson_near-boson_far)/boson_denominator
            fermion_near, fermion_far = q_f**l, q_f**(period-l)
            fermion_denominator = 2*b*(1+q_f**period)
            temporal = (fermion_near+fermion_far)/fermion_denominator
            H = (fermion_near-fermion_far)/(sinh_f*fermion_denominator)
            scalar_product = G_plus*(b-cosh_f)*H
            temporal_product = G_plus*temporal
            mixed_product = magnetic*sinh_b*G_minus*H
            increments = [
                (magnetic-electric)*scalar_product,
                (electric+magnetic)*temporal_product+2*mixed_product,
                electric*temporal_product+mixed_product,
                -electric*scalar_product,
                (magnetic-electric)*temporal_product,
                (electric+magnetic)*scalar_product,
            ]
            at_times[l] = [a+weight*b for a,b in zip(at_times[l], increments)]
    c1,c2 = at_times[t][:2]
    tau1,tau2,s1,s2 = [(plus-minus)/2 for minus,plus in
                       zip(at_times[t-1][2:], at_times[t+1][2:])]
    numerator = s2*tau1-s1*tau2
    determinant = c1*tau2-c2*tau1
    assert numerator.positive()
    assert determinant.positive()
    quotient = numerator/determinant
    assert quotient.enclosed_by(Fraction(119, 10**6), Fraction(120, 10**6))
    return {"all_original_spatial_grid_points": period**3,
            "nonzero_orbit_values":len(counts),
            "thermal_times": [t-1,t,t+1],
            "six_complete_rows": {name: value.decimal_enclosure() for name,value in
                                  zip(("c1", "c2", "tau1", "tau2", "s1", "s2"),
                                      (c1,c2,tau1,tau2,s1,s2))},
            "numerator": numerator.rational_endpoints(),
            "determinant": determinant.rational_endpoints(),
            "quotient": quotient.rational_endpoints(),
            "quotient_decimal_enclosure": quotient.decimal_enclosure()}


def main():
    # Uniform determinant floor obtained from the inherited all-period bound.
    assert 1+Fraction(1,2592)+2*Fraction(22,7)**2/81 < Fraction(5,4)
    exponent_upper = (2*Fraction(22,7)
                      +2*Fraction(22,7)*Fraction(2592,2591)
                      +2*Fraction(22,7)**2*Fraction(2592,2591)/9
                      +Fraction(36,2591))
    assert exponent_upper < 15
    assert Fraction(49152,25*3**15*36**9) == Fraction(1,400*3**32)
    result = complete_rows(36, coerce(Fraction(-1,2592)))
    print(json.dumps({"status":"pass", "precision_bits":BITS,
                      "arithmetic":"exact integer outward intervals",
                      "scope":"original N=36 compact g-downarrow-zero reference",
                      "physical_beta_4_log_36_evaluated":False,
                      "new_scientific_completion_credit":0,
                      "uniform_reference_determinant_floor":str(Fraction(1,400*3**32)),
                      "uniform_floor_exponent_upper":str(exponent_upper),
                      "result":result}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
