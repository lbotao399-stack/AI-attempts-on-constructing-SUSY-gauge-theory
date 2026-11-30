"""Exact SU(2) class-angle projection and rational bounds on the two-history density."""

from fractions import Fraction
from math import factorial


def next_polynomial(current, previous):
    result = [0] + list(current)
    for index, value in enumerate(previous):
        result[index] -= value
    return result


def traces(power, half_trace, count):
    # The roots of C_power(x) - 2*half_trace are the possible fundamental traces.
    previous, current = [2], [0, 1]
    for _ in range(2, power + 1):
        previous, current = current, next_polynomial(current, previous)
    current[0] -= 2 * half_trace
    assert current[-1] == 1
    sums = [power]
    for order in range(1, count + 1):
        total = sum(current[-1-j] * sums[order-j] for j in range(1, min(order, power+1)))
        if order <= power:
            total += order * current[-1-order]
        sums.append(-total)
    return sums


def projection(power, half_trace, last):
    sums = traces(power, half_trace, last+2)
    moments = [Fraction(4*sums[k]-sums[k+2], 2*power) for k in range(last)]
    previous, current = [], [1]
    cosines = [1, half_trace]
    for _ in range(2, (last+1)//power + 1):
        cosines.append(2*half_trace*cosines[-1]-cosines[-2])
    for dimension in range(1, last+1):
        value = sum(c*moments[i] for i, c in enumerate(current))
        expected = 0
        for mode, sign in ((dimension-1, 1), (dimension+1, -1)):
            if mode % power == 0:
                expected += sign*cosines[mode//power]
        assert value == expected, (power, half_trace, dimension, value, expected)
        previous, current = current, next_polynomial(current, previous)


def density_bits(power, side, stiffness):
    dimension = power-1
    first = ((stiffness/2)**(dimension-1)/factorial(dimension))**side
    ratio = (stiffness/(2*(dimension+1)))**side
    assert ratio < 1
    error = first*(dimension/(1-ratio) + ratio/(1-ratio)**2)
    # (1+error)^k <= exp(k*error) <= 1/(1-k*error) for k*error < 1.
    total = 2*side**3*error
    assert total < 1
    bound = total/(1-total)
    bits = max(0, (bound.denominator // bound.numerator).bit_length()-1)
    assert bound < Fraction(1, 2**bits)
    return bits


if __name__ == "__main__":
    samples = (Fraction(-1), Fraction(-1, 3), Fraction(0), Fraction(2, 5), Fraction(1))
    tested = 0
    for power in range(3, 19):
        for half_trace in samples:
            projection(power, half_trace, 8*power)
            tested += 8*power
    print(tested, "exact conditional character means, including both endpoints")
    for power in (7, 9, 13):
        bits = density_bits(power, 4, Fraction(91, 25))
        print(f"h={power}, two histories on side 4, absolute density error < 2^(-{bits})")
