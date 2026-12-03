"""Exact checks of the twisted charge recurrence and flat-field mass separation."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def determinant(matrix):
    rows = [row.copy() for row in matrix]
    value = F(1)
    for i in range(len(rows)):
        pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot is None:
            return F(0)
        if pivot != i:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            value = -value
        value *= rows[i][i]
        for j in range(i + 1, len(rows)):
            if rows[j][i]:
                factor = rows[j][i] / rows[i][i]
                for k in range(i + 1, len(rows)):
                    rows[j][k] -= factor * rows[i][k]
    return value


def check_transfer(period, u, twist, half_tangent):
    angle_parameters = [half_tangent, -half_tangent] + [F(0)] * (period - 2)
    matrix = [[F(0)] * (2 * period) for _ in range(2 * period)]
    aa, ab, ba, bb = F(1), F(0), F(0), F(1)
    pivots = []
    for time, tangent in enumerate(angle_parameters):
        cosine = (1 - tangent**2) / (1 + tangent**2)
        sine = 2 * tangent / (1 + tangent**2)
        pivot = u + 1 - cosine
        pivots.append(pivot)
        plus, minus = 2*time, 2*time + 1
        matrix[plus][plus] += pivot
        matrix[plus][minus] += sine
        matrix[minus][plus] -= sine
        matrix[minus][minus] += pivot
        matrix[plus][2*((time - 1) % period)] -= (-1 if time == 0 else 1) / twist
        matrix[minus][2*((time + 1) % period) + 1] -= (-1 if time + 1 == period else 1) * twist
        a, b, c = 1/pivot, -sine/pivot, (pivot**2 + sine**2)/pivot
        aa, ab, ba, bb = a*aa + b*ba, a*ab + b*bb, b*aa + c*ba, b*ab + c*bb
    assert aa*bb - ab*ba == 1
    trace = aa + bb
    assert determinant(matrix) == prod(pivots) * (twist**period + twist**(-period) + trace)
    if not half_tangent:
        assert trace == u**period + u**(-period)
        assert twist**(2*period) + trace*twist**period + 1 == (
            (twist**period + u**period) * (twist**period + u**(-period))
        )


def check_dispersion():
    # Both sides have degree at most two in each variable. Three nodes per
    # variable establish the identity over the rationals by interpolation.
    for k, *spatial in product((F(1, 2), F(2, 3), F(1)), repeat=4):
        w = sum(spatial)
        r = sum(x*(2-x) for x in spatial)
        difference = k*((k+w)**2 + 1 + r) - (k+w)*(k*k+1)
        pair_sum = sum(x*y for x, y in combinations(spatial, 2))
        assert difference == (k*k+2*k-1)*w + 2*k*pair_sum
    for k, v in ((F(1, 2), F(3, 4)), (F(2591, 2592), F(5183, 5184))):
        assert (k + 1/k - v - 1/v) / 2 == (v-k)*(1-k*v)/(2*k*v) > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the verifier with assertions enabled")
    for period, u, twist, tangent in product(
        (3, 4, 7), (F(3, 4), F(1)), (F(-3, 2), F(1), F(4, 3)), (F(0), F(1, 7))
    ):
        check_transfer(period, u, twist, tangent)
    check_transfer(36, F(2591, 2592), F(7, 6), F(1, 11))
    check_dispersion()
    print("37 direct antiperiodic charge determinants, flat twist factorization, "
          "and the three-axis dispersion identity passed.")
