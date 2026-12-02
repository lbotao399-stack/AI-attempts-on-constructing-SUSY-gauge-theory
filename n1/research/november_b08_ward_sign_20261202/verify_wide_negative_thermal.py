"""Exact outward rational enclosures for the full free thermal Ward comparator.

No floating point arithmetic or external numerical libraries are used.  All
arithmetic intervals have dyadic rational endpoints.  Trigonometric values are
enclosed by Machin's pi identity and alternating Taylor series; roots use isqrt.
The finite certificate covers every 3 | N, 36 <= N < 96, at m = -1/2.
The analytic-tail constants in wide_negative_thermal_comparator.md are also checked.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import factorial, isqrt, prod
import argparse
import json

PRECISION = 176
UNIT = 1 << PRECISION


def ceildiv(a, b):
    return -((-a) // b)


class Interval:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None, scaled=False):
        if scaled:
            self.lo, self.hi = lo, hi
        elif isinstance(lo, Interval):
            self.lo, self.hi = lo.lo, lo.hi
        else:
            value = Fraction(lo)
            self.lo = value.numerator * UNIT // value.denominator
            self.hi = ceildiv(value.numerator * UNIT, value.denominator)
        assert self.lo <= self.hi

    def __add__(self, other):
        other = Interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi, True)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo, True)

    def __sub__(self, other):
        return self + (-Interval(other))

    def __rsub__(self, other):
        return Interval(other) + (-self)

    def __mul__(self, other):
        other = Interval(other)
        products = [self.lo * other.lo, self.lo * other.hi,
                    self.hi * other.lo, self.hi * other.hi]
        return Interval(min(products) // UNIT, ceildiv(max(products), UNIT), True)

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo > 0 or self.hi < 0
        return Interval(UNIT * UNIT // self.hi,
                        ceildiv(UNIT * UNIT, self.lo), True)

    def __truediv__(self, other):
        return self * Interval(other).reciprocal()

    def __rtruediv__(self, other):
        return Interval(other) * self.reciprocal()

    def __pow__(self, exponent):
        assert isinstance(exponent, int)
        if exponent < 0:
            return self.reciprocal() ** (-exponent)
        result, base = Interval(1), self
        while exponent:
            if exponent & 1:
                result = result * base
            base = base * base
            exponent >>= 1
        return result

    def sqrt(self):
        assert self.lo >= 0
        lower = isqrt(self.lo * UNIT)
        upper = isqrt(self.hi * UNIT)
        if upper * upper < self.hi * UNIT:
            upper += 1
        return Interval(lower, upper, True)

    def lower(self):
        return Fraction(self.lo, UNIT)

    def upper(self):
        return Fraction(self.hi, UNIT)

    def decimal_enclosure(self, denominator=10**12):
        return [self.lo * denominator // UNIT,
                ceildiv(self.hi * denominator, UNIT), denominator]


def arctan_reciprocal(q, terms):
    total = sum((Fraction((-1)**j, (2*j+1)*q**(2*j+1))
                 for j in range(terms)), Fraction(0))
    following = Fraction((-1)**terms, (2*terms+1)*q**(2*terms+1))
    return min(total, total + following), max(total, total + following)


def pi_interval():
    left5, right5 = arctan_reciprocal(5, 72)
    left239, right239 = arctan_reciprocal(239, 24)
    lower = 16*left5 - 4*right239
    upper = 16*right5 - 4*left239
    assert lower > Fraction(3)
    assert upper < Fraction(22, 7)
    assert upper**2 < 10
    return Interval(Interval(lower).lo, Interval(upper).hi, True)


PI = pi_interval()


def sine_first_quadrant(x):
    assert x.lo >= 0 and x.hi <= (PI / 2).hi
    term, total = x, x
    square = x * x
    # Sum indices 0..39. The exact alternating remainder is positive and no
    # larger than the index-40 term, uniformly for 0 <= x <= pi/2.
    for j in range(1, 40):
        term = term * square / ((2*j)*(2*j+1))
        total = total + ((-term) if j & 1 else term)
    following = term * square / (80*81)
    return Interval(total.lo, total.hi + following.hi, True)


def full_thermal_rows(period):
    assert period >= 36 and period % 3 == 0
    lag = period // 3
    shifts = []
    for k in range(period // 2 + 1):
        if k == 0:
            shifts.append(Interval(0))
        elif 2*k == period:
            shifts.append(Interval(2))
        else:
            sine = sine_first_quadrant(PI * k / period)
            shifts.append(2*sine*sine)
    rows = [[Interval(0) for _ in range(3)] for _ in range(2)]
    a_zero = Interval(Fraction(1, 2))
    for modes in combinations_with_replacement(range(len(shifts)), 3):
        multiplicity = factorial(3) // prod(factorial(modes.count(k)) for k in set(modes))
        multiplicity *= prod(1 if k == 0 or 2*k == period else 2 for k in modes)
        if modes == (0, 0, 0):
            for spin_index, length in enumerate((lag, period-lag)):
                value = 3*a_zero**(length-1)/(period*(1+a_zero**period))
                derivative = (1 if spin_index == 0 else -1)*(a_zero-1/a_zero)/2
                rows[spin_index][0] += value
                rows[spin_index][1] += value*derivative
                rows[spin_index][2] += value*derivative
            continue
        y = [shifts[k] for k in modes]
        w = sum(y)
        a = a_zero + w
        offset = ((a-1)**2 + sum(v*(2-v) for v in y))/(2*a)
        sinh_f = (offset*(2+offset)).sqrt()
        exp_f = 1+offset+sinh_f
        spin = (a-1-offset)/sinh_f
        c = [1-v/2 for v in y]
        sinh_g = (w*(2+w)).sqrt()
        exp_g = 1+w+sinh_g
        magnetic = sum(c[i]*c[j]*2*(y[i]+y[j]) for i, j in combinations(range(3), 2))
        electric = (1+w/2)*sum(ci*2*(w-v) for ci, v in zip(c, y))
        cross = magnetic*sinh_g/sinh_f
        normalization = multiplicity/(4*a*sinh_g*(1+exp_f**-period)*(1-exp_g**-period))
        for direction in (1, -1):
            fermion_length = lag if direction == 1 else period-lag
            for photon in (1, -1):
                photon_length = lag if photon == 1 else period-lag
                weight = normalization*exp_f**-fermion_length*exp_g**-photon_length
                exponential = (exp_f if direction == 1 else 1/exp_f)*(exp_g if photon == 1 else 1/exp_g)
                derivative = (1/exponential-exponential)/2
                for spin_index, sigma in enumerate((1, -1)):
                    ee = electric*(1-direction*sigma*spin)
                    bb = magnetic*(1+direction*sigma*spin)
                    em = direction*photon*cross
                    full = ee+bb+2*em
                    rows[spin_index][0] += weight*full
                    rows[spin_index][1] += weight*derivative*full
                    rows[spin_index][2] += weight*derivative*(ee+em)
    return rows


def verify_period(period):
    # The original common factor N^-3 is omitted in rows and cancels below.
    rows = full_thermal_rows(period)
    assert all(r[0].lo > 0 for r in rows)
    matrix = [[r[1]/r[0], r[2]/r[0]] for r in rows]
    determinant = matrix[0][0]*matrix[1][1]-matrix[1][0]*matrix[0][1]
    frobenius_squared = sum(v*v for row in matrix for v in row)
    denominator = -(matrix[1][1]+matrix[0][1])
    assert determinant.upper() < Fraction(-1, 2)
    assert frobenius_squared.upper() < 9
    assert denominator.lower() > Fraction(3, 4)
    return {"N": period, "mass": "-1/2",
            "P_over_2pp": determinant.decimal_enclosure(),
            "delta_over_2pp": denominator.decimal_enclosure(),
            "normalized_matrix_smallest_singular_value_gt": "1/6"}


def exp_upper(x, terms):
    x = Fraction(x)
    total = sum((x**j/Fraction(factorial(j)) for j in range(terms)), Fraction(0))
    first = x**terms/Fraction(factorial(terms))
    ratio = x/Fraction(terms+1)
    assert ratio < 1
    return total + first/(1-ratio)


def verify_analytic_constants():
    assert Fraction(44, 21)+Fraction(40, 9*96) < Fraction(9, 4)
    assert exp_upper(Fraction(9, 4), 60) < 10
    exp32_lower = sum((Fraction(32**j, factorial(j)) for j in range(120)), Fraction(0))
    assert exp32_lower > 20*24192*96**4
    assert Fraction(9, 35)-Fraction(1, 20) > Fraction(1, 5)
    assert Fraction(27, 140) > Fraction(1, 10)
    assert Fraction(18, 35) > Fraction(1, 2)
    assert 1+Fraction(2, 3)+Fraction(2, 3)**2/2 > Fraction(5, 3)
    r = Fraction(3, 5)
    assert r*(1+4*r+r*r)/(1-r)**4 == Fraction(705, 8)
    assert 60320*Fraction(705, 8)+6 < 6000000
    assert 63*60320*Fraction(705, 8)+Fraction(9, 2) < 340000000
    assert Fraction(2, 25)/(680000000*6000000) > Fraction(1, 60000000000000000)
    return {"all_N_ge": 96, "raw_P_upper_coefficient": "-4/25",
            "raw_P_scale": "N^-8 * 2^(-2N/3)",
            "normalized_matrix_smallest_singular_value_ge": "1/60000000000000000"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--period", nargs="*", type=int)
    args = parser.parse_args()
    print(json.dumps({"analytic_constants": verify_analytic_constants()}), flush=True)
    periods = args.period if args.period else range(36, 96, 3)
    for period in periods:
        print(json.dumps(verify_period(period)), flush=True)
