#!/usr/bin/env python3
"""Finite exact-algebra checks for overlap_flat_circle_budget_dec17.md."""

from fractions import Fraction
from math import sqrt


def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def csub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cconj(a):
    return (a[0], -a[1])


def cscale(q, a):
    return (q * a[0], q * a[1])


def circle(y):
    """The scalar eigenvalue (1+i y)^(-1), in exact rationals."""
    den = 1 + y * y
    return (Fraction(1, den), Fraction(-y, den))


def unit_phase(t):
    """A rational point on the unit circle."""
    den = 1 + t * t
    return (Fraction(1 - t * t, den), Fraction(2 * t, den))


def zero():
    return (Fraction(0), Fraction(0))


def one():
    return (Fraction(1), Fraction(0))


def real(a):
    return a[0]


def abs2(a):
    return cmul(cconj(a), a)[0]


def mark(a):
    return sum(Fraction(1) - real(x) for x in a) / 4


def hs2(a):
    return sum(abs2(x) for x in a)


def sub_vec(a, b):
    return [csub(x, y) for x, y in zip(a, b)]


def weighted_mean(samples, weights):
    total = sum(weights)
    return [
        cscale(Fraction(1, total),
               sum_complex(cscale(w, sample[j])
                           for sample, w in zip(samples, weights)))
        for j in range(len(samples[0]))
    ]


def sum_complex(items):
    out = zero()
    for item in items:
        out = cadd(out, item)
    return out


def pairing(a, b):
    return sum(cmul(cconj(x), y)[0] for x, y in zip(a, b))


def variance_trace(samples, weights, mean):
    total = sum(weights)
    return sum(w * hs2(sub_vec(sample, mean))
               for sample, w in zip(samples, weights)) / total


def check_circle_and_pointwise(samples, comparators):
    for a, b in zip(samples, comparators):
        for x in a + b:
            assert real(x) == abs2(x)
            assert abs2(x) <= 1
        delta = sub_vec(a, b)
        rhs = (mark(b)
               - pairing(sub_vec([one()] * len(b), b), delta) / 2
               + hs2(delta) / 4)
        assert mark(a) == rhs


def check_conditional(samples, weights, comparator):
    mean = weighted_mean(samples, weights)
    variance = variance_trace(samples, weights, mean)
    lhs = sum(w * mark(a) for a, w in zip(samples, weights)) / sum(weights)
    delta_mean = sub_vec(mean, comparator)
    rhs = (mark(comparator)
           - pairing(sub_vec([one()] * len(comparator), comparator), delta_mean) / 2
           + (hs2(delta_mean) + variance) / 4)
    assert lhs == rhs
    if mark(comparator) <= Fraction(1, 16):
        prediction = -pairing(
            sub_vec([one()] * len(comparator), comparator), delta_mean
        ) / 2
        assert float(prediction) <= 0.25 * sqrt(float(hs2(delta_mean))) + 1e-14
    return mean, variance, lhs


def check_two_level(samples, weights, fine_groups, coarse_groups,
                    comparators, cutoffs):
    def budget(groups):
        total = sum(weights)
        positive = Fraction(0)
        linear = Fraction(0)
        for group in groups:
            comparator = comparators[group[0]]
            cutoff = cutoffs[group[0]]
            assert all(comparators[i] == comparator for i in group)
            assert all(cutoffs[i] == cutoff for i in group)
            group_samples = [samples[i] for i in group]
            group_weights = [weights[i] for i in group]
            mean = weighted_mean(group_samples, group_weights)
            variance = variance_trace(group_samples, group_weights, mean)
            group_weight = sum(group_weights)
            positive += cutoff * group_weight * (
                variance + hs2(sub_vec(mean, comparator)))
            linear += cutoff * group_weight * pairing(
                sub_vec([one()] * len(comparator), comparator),
                sub_vec(mean, comparator),
            )
        return positive / total, linear / total

    fine = budget(fine_groups)
    coarse = budget(coarse_groups)
    assert fine == coarse


def diagonal_matrix(a):
    return [[a[i] if i == j else zero() for j in range(len(a))]
            for i in range(len(a))]


def matrix_adjoint(a):
    return [[cconj(a[j][i]) for j in range(len(a))] for i in range(len(a))]


def matrix_product(a, b):
    return [[sum_complex(cmul(a[i][k], b[k][j]) for k in range(len(a)))
             for j in range(len(a))] for i in range(len(a))]


def matrix_sub(a, b):
    return [[csub(a[i][j], b[i][j]) for j in range(len(a))]
            for i in range(len(a))]


def matrix_hs2(a):
    return sum(abs2(x) for row in a for x in row)


def matrix_mark(a):
    return (Fraction(len(a)) - sum(real(a[i][i]) for i in range(len(a)))) / 4


def check_frame_invariance(a, b):
    # A non-diagonal exact orthogonal frame mixes the first two terminal rows.
    q = Fraction(3, 5)
    r = Fraction(4, 5)
    u = [[zero() for _ in range(4)] for _ in range(4)]
    u[0][0], u[0][1] = (q, Fraction(0)), (-r, Fraction(0))
    u[1][0], u[1][1] = (r, Fraction(0)), (q, Fraction(0))
    u[2][2] = one()
    u[3][3] = one()
    identity = diagonal_matrix([one()] * 4)
    assert matrix_product(matrix_adjoint(u), u) == identity

    a_matrix = diagonal_matrix(a)
    b_matrix = diagonal_matrix(b)
    framed_a = matrix_product(matrix_product(matrix_adjoint(u), a_matrix), u)
    framed_b = matrix_product(matrix_product(matrix_adjoint(u), b_matrix), u)
    assert matrix_mark(framed_a) == matrix_mark(a_matrix) == mark(a)
    assert matrix_mark(framed_b) == matrix_mark(b_matrix) == mark(b)
    assert matrix_hs2(matrix_sub(framed_a, framed_b)) == hs2(sub_vec(a, b))
    assert matrix_product(matrix_adjoint(framed_a), framed_a) == [
        [cscale(Fraction(1, 2), cadd(framed_a[i][j], cconj(framed_a[j][i])))
         for j in range(4)] for i in range(4)
    ]


def main():
    # Four exact terminal eigenvalue rows. Zero entries explicitly test
    # accidental/topological kernel blocks.
    samples = [
        [circle(0), circle(1), circle(2), zero()],
        [circle(Fraction(1, 2)), circle(-1), circle(3), zero()],
        [circle(-2), circle(Fraction(2, 3)), circle(1), circle(4)],
        [circle(1), circle(-3), circle(Fraction(1, 3)), circle(-4)],
    ]
    safe = [circle(0), circle(0), circle(Fraction(1, 4)), circle(0)]
    other = [circle(Fraction(1, 3)), circle(0), circle(0), circle(Fraction(1, 5))]
    comparators = [safe, safe, other, other]
    weights = [1, 3, 2, 4]

    check_circle_and_pointwise(samples, comparators)
    check_conditional(samples[:2], weights[:2], safe)
    check_conditional(samples[2:], weights[2:], other)
    check_two_level(
        samples,
        weights,
        fine_groups=[[0], [1], [2], [3]],
        coarse_groups=[[0, 1], [2, 3]],
        comparators=[safe, safe, other, other],
        cutoffs=[Fraction(1, 3), Fraction(1, 3),
                 Fraction(3, 4), Fraction(3, 4)],
    )
    check_frame_invariance(samples[0], safe)

    print("PASS: exact flat-circle identity, conditional prediction/variance budget,")
    print("two-level discarded-mean transfer, kernel blocks, and frame invariance")


if __name__ == "__main__":
    main()
