"""Two finite exterior-algebra replays of the conditioned soft action, over the Gaussian rationals."""

import itertools
import math
from collections import defaultdict

import sympy as s
from sympy.physics.matrices import msigma

N = 12


def gaussian_rational(value):
    return s.QQ_I.from_sympy(s.expand(value))


def wedge(left, right):
    result = defaultdict(int)
    for first, a in left.items():
        for second, b in right.items():
            if first & second:
                continue
            sign = 1
            bits = second
            while bits:
                bit = bits & -bits
                if (first >> bit.bit_length()).bit_count() & 1:
                    sign = -sign
                bits ^= bit
            result[first | second] += sign * a * b
    return {key: value for key, value in result.items() if value}


def add(target, source, factor):
    for key, value in source.items():
        target[key] = target.get(key, 0) + factor * value
    return {key: value for key, value in target.items() if value}


def two_form(matrix):
    assert matrix.T == -matrix
    return {(1 << u) | (1 << v): gaussian_rational(matrix[u, v])
            for u, v in itertools.combinations(range(N), 2) if matrix[u, v]}


def physical_bilinears():
    gamma = [s.kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)]
    gamma.append(s.kronecker_product(msigma(1), s.eye(2)))
    charge = s.kronecker_product(s.eye(3), gamma[1] * gamma[3])
    axes = [s.eye(3)[:, j] for j in range(3)]
    ad = [s.Matrix.hstack(*(axis.cross(x) for x in axes)) for axis in axes]
    return [two_form(charge * s.kronecker_product(color, direction))
            for direction in gamma for color in ad], two_form(charge)


def all_powers(form):
    power = {0: 1}
    for k in range(7):
        yield k, power
        power = wedge(power, form)


def exponential(form):
    result = {}
    for degree, power in all_powers(form):
        result = add(result, power, (s.QQ_I.one / math.factorial(degree)))
    return result


def gaussian_moments(mean, variance):
    moments = [1, mean]
    for degree in range(1, 6):
        moments.append(mean * moments[-1] + degree * variance * moments[-2])
    return moments


def check(means, variance, bilinears, charge_pf):
    cumulant, average = {}, {0: 1}
    for mean, blade in zip(means, bilinears):
        # blade is ζᵀCγ^μ ad(T_i)ζ/2 in ordered exterior coordinates.
        cumulant = add(cumulant, blade, -mean)
        cumulant = add(cumulant, wedge(blade, blade), s.QQ_I.convert(variance) / 2)
        averaged_blade = {}
        for k, power in all_powers(blade):
            moment = gaussian_moments(mean, variance)[k]
            scale = (-1)**k * moment * (s.QQ_I.one / math.factorial(k))
            averaged_blade = add(averaged_blade, power, scale)
        average = wedge(average, averaged_blade)
    result = exponential(cumulant)
    assert result == average
    gram = s.Matrix(4, 3, means).T * s.Matrix(4, 3, means)
    second = (gram.trace()**2 - (gram * gram).trace()) // 2
    expected = 4 * (gram.det() + 2 * variance * second +
                    6 * variance**2 * gram.trace() + 24 * variance**3)
    assert s.QQ_I.convert(expected) == result[(1 << N) - 1] / charge_pf
    return len(result)


if __name__ == "__main__":
    bilinears, charge = physical_bilinears()
    charge_pf = exponential(charge)[(1 << N) - 1]
    examples = ([0] * N, [((i*i+3*i+1) % 9) - 4 for i in range(N)])
    for mean in examples:
        print("2048 even coefficients, nonzero", check(mean, 2, bilinears, charge_pf))
