"""Certify the fixed-mass odds resultant of the infinitesimal static Cartan pair."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import ceil, floor, isqrt


DENOMINATOR = 2**140


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    @classmethod
    def point(cls, value):
        return cls(F(value), F(value))

    @classmethod
    def outward(cls, lo, hi):
        return cls(F(floor(lo * DENOMINATOR), DENOMINATOR),
                   F(ceil(hi * DENOMINATOR), DENOMINATOR))

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        values = [x*y for x, y in product((self.lo, self.hi), (other.lo, other.hi))]
        return Interval.outward(min(values), max(values))

    def __truediv__(self, other):
        assert other.lo * other.hi > 0
        return self * Interval.outward(1 / other.hi, 1 / other.lo)

    def sqrt(self):
        assert self.lo > 0
        return Interval(F(isqrt(floor(self.lo * DENOMINATOR**2)), DENOMINATOR),
                        F(isqrt(floor(self.hi * DENOMINATOR**2)) + 1, DENOMINATOR))


@dataclass(frozen=True)
class Jet:
    value: Interval
    derivative: Interval

    @classmethod
    def constant(cls, value):
        return cls(Interval.point(value), Interval.point(0))

    def __add__(self, other):
        return Jet(self.value + other.value, self.derivative + other.derivative)

    def __neg__(self):
        return Jet(-self.value, -self.derivative)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return Jet(self.value * other.value,
                   self.value * other.derivative + self.derivative * other.value)

    def __truediv__(self, other):
        value = self.value / other.value
        return Jet(value, (self.derivative - value * other.derivative) / other.value)

    def sqrt(self):
        value = self.value.sqrt()
        return Jet(value, self.derivative / (value + value))

    def __pow__(self, exponent):
        assert isinstance(exponent, int) and exponent >= 0
        result = Jet.constant(1)
        for _ in range(exponent):
            result *= self
        return result

    def enlarge(self, radius):
        error = Interval(-radius, radius)
        return Jet(self.value + error, self.derivative + error)


def magnetic_row(cosine, mass):
    """Return the two scaled centered projections, with their bare-mass derivatives."""
    one, two = Jet.constant(1), Jet.constant(2)
    a = mass + Jet.constant(2 - cosine)
    c = (a*a + Jet.constant(2 - cosine*cosine)) / (two*a)
    q = one / (c + (c*c - one).sqrt())
    factor = q / (a * ((one - q*q) * (one + q**36)))

    def kernel(distance):
        return factor * (q**distance - q**(36-distance))

    j10, j11, j12, j13, j14 = [kernel(j) for j in range(10, 15)]
    square = Jet.constant(1 + cosine)
    return (square * (two*j12 - j10 - j14),
            square * (two*a*(j13 - j11) - (j14 - j10)))


def ordered(first, second):
    return first[1]*second[0] - first[0]*second[1]


def fixed_mass_resultant(mass):
    # The magnetic and electric responses have the same magnitude of spatial momentum.
    fields = [magnetic_row(cosine, mass) for cosine in (F(1, 2), F(0))]
    radius = F(1, 10**43)
    magnetic = [(x.enlarge(radius), y.enlarge(radius)) for x, y in fields]
    mixing = [((-x).enlarge(radius), y.enlarge(radius)) for x, y in fields]
    coefficients = (ordered(magnetic[0], mixing[0]),
                    ordered(magnetic[0], mixing[1]) + ordered(magnetic[1], mixing[0]),
                    ordered(magnetic[1], mixing[1]))
    c, b, a = [entry.value for entry in coefficients]
    f, e, d = [entry.derivative for entry in coefficients]
    first = a*f - c*d
    return first*first - (a*e - b*d)*(b*f - c*e)


def main():
    # At epsilon=0 the half-trace of every reference plaquette equals one.
    q = F(80, 36**8)
    exponent = F(6 * 36**4, 80) * q**6 / (1-q)
    assert 0 < exponent < 1
    assert exponent / (1-exponent) < F(1, 10**57)
    assert 128 * 1024**2 * F(1, 10**57) < F(1, 10**43)
    values = []
    for j in range(64):
        interval = Interval(F(-1, 2592) + F(2*j, 64*2592),
                            F(-1, 2592) + F(2*(j+1), 64*2592))
        values.append(fixed_mass_resultant(Jet(interval, Interval.point(1))))
    lower = min(v.lo for v in values) * 10**40
    upper = max(v.hi for v in values) * 10**40
    assert -20598 < lower <= upper < -6407
    print('64 mass cells, normalized center-summed limiting resultant times 10^40:',
          floor(lower), ceil(upper))


if __name__ == '__main__':
    main()
