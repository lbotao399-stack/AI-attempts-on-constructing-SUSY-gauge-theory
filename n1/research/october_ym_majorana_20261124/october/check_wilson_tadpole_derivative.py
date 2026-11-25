"""Check the differentiated ninth inverse power over the rational ring Q[t]/(t^3)."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product

from check_wilson_regulator_divided_differences import multiply, upper_triangular_inverse


@dataclass(frozen=True)
class Taylor:
    constant: F
    first: F = F(0)
    quadratic: F = F(0)

    def __add__(self, other):
        other = lift(other)
        return Taylor(self.constant + other.constant, self.first + other.first,
                      self.quadratic + other.quadratic)

    __radd__ = __add__

    def __neg__(self):
        return Taylor(-self.constant, -self.first, -self.quadratic)

    def __mul__(self, other):
        other = lift(other)
        return Taylor(self.constant * other.constant,
                      self.constant * other.first + self.first * other.constant,
                      self.constant * other.quadratic + self.first * other.first
                      + self.quadratic * other.constant)

    __rmul__ = __mul__

    def inverse(self):
        a = 1 / self.constant
        return Taylor(a, -self.first * a**2, self.first**2 * a**3 - self.quadratic * a**2)

    def __truediv__(self, other):
        return self * lift(other).inverse()

    def __rtruediv__(self, other):
        return other * self.inverse()


def lift(value):
    return value if isinstance(value, Taylor) else Taylor(F(value))


def sin_cos(tangent_half):
    denominator = 1 + tangent_half**2
    return 2*tangent_half/denominator, (1 - tangent_half**2)/denominator


def check(mu, half0, half1, casimir):
    sine0, cosine0 = sin_cos(half0)
    sine1, cosine1 = sin_cos(half1)
    s = 4 - 2*cosine0 - 2*cosine1
    x = 1/(s + mu**2)
    direct = F(7, 11)
    product_trace = 4 * casimir * sine1**2
    matrix = [
        [lift(s+mu**2), 1, 1, direct],
        [0, Taylor(s+mu**2, 2*sine0, cosine0), 0, product_trace],
        [0, 0, Taylor(s+mu**2, -2*sine0, cosine0), product_trace],
        [0, 0, 0, lift(s+mu**2)],
    ]
    inverse = upper_triangular_inverse(matrix)
    power = inverse
    for _ in range(8):
        power = multiply(power, inverse)
    denominator = s + mu**20*x**9
    actual = (direct + mu**20 * power[0][3])/denominator
    expected = 8*casimir*sine1**2*mu**20/denominator * (3960*x**13*sine0**2 - 330*x**12*cosine0)
    assert actual.first == 0
    assert 2*actual.quadratic == expected


if __name__ == "__main__":
    cases = list(product([F(1),F(1,3)], [F(0),F(1,2),F(-3,2)], [F(0),F(2,3),F(-1,4)], [F(2),F(5,3)]))
    for case in cases:
        check(*case)
    print(f"{len(cases)} rational Taylor-ring cases passed through second order in both momentum routings.")
