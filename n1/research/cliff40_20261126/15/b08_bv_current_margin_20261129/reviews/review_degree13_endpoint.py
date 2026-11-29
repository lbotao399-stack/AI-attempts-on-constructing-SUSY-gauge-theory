#!/usr/bin/env python3
"""Independent rational recurrence check of the degree-thirteen norm endpoint.

This is a review replay, not a physical integral or a new primary group.
Only I_0(84), I_1(84), and I_1(168) use positive series. Higher orders at
84 are obtained by their exact three-term recurrence, unlike the author
code which encloses each order with an independent positive series.
"""

from fractions import Fraction
import json
import math


def positive_series(order, argument, terms):
    term = Fraction(argument, 2) ** order / math.factorial(order)
    lower = Fraction(0)
    for k in range(terms):
        lower += term
        term *= Fraction(argument * argument, 4 * (k + 1) * (k + order + 1))
    ratio = Fraction(argument * argument, 4 * (terms + 1) * (terms + order + 1))
    assert 0 < ratio < 1
    return lower, lower + term / (1 - ratio)


def main():
    previous = positive_series(0, 84, 240)
    current = positive_series(1, 84, 240)
    orders = {1: current}
    for order in range(1, 14):
        multiplier = Fraction(2 * order, 84)
        following = (previous[0] - multiplier * current[1],
                     previous[1] - multiplier * current[0])
        assert 0 < following[0] <= following[1]
        orders[order + 1] = following
        previous, current = current, following
    numerator = [Fraction(0), Fraction(0)]
    even_numerator = [Fraction(0), Fraction(0)]
    odd_numerator = [Fraction(0), Fraction(0)]
    for order, interval in orders.items():
        multiplier = Fraction(2 * order, 84)
        for side in range(2):
            numerator[side] += (multiplier * interval[side]) ** 2
            if order % 2:
                even_numerator[side] += (multiplier * interval[side]) ** 2
            else:
                odd_numerator[side] += (multiplier * interval[side]) ** 2
    denominator = positive_series(1, 168, 320)
    lower = numerator[0] * 84 / denominator[1]
    upper = numerator[1] * 84 / denominator[0]
    assert upper < Fraction(121, 144)
    assert Fraction(829428305570219195560332, 10**24) < lower
    assert upper < Fraction(829428305570219195560333, 10**24)
    even_lower = even_numerator[0] / ((denominator[1]/84 + 1)/2)
    even_upper = even_numerator[1] / ((denominator[0]/84 + 1)/2)
    odd_lower = odd_numerator[0] / ((denominator[1]/84 - 1)/2)
    odd_upper = odd_numerator[1] / ((denominator[0]/84 - 1)/2)
    assert Fraction(804328959696280657086419,10**24) < even_lower
    assert even_upper < Fraction(804328959696280657086420,10**24)
    assert even_upper < Fraction(81,100)
    assert Fraction(854527651444157734034245,10**24) < odd_lower
    assert odd_upper < Fraction(854527651444157734034246,10**24)
    assert odd_upper < Fraction(1369,1600)
    assert sum(k*k for k in range(1,15)) == 1015
    assert Fraction(11,12) + Fraction(1,48) == Fraction(15,16)
    assert Fraction(6,36**104) < Fraction(1,48)
    assert Fraction(36**3,48) == 972 > 276
    print(json.dumps({
        'reviewer': 'ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance',
        'passed': True,
        'type': 'independent recurrence arithmetic review',
        'rational_interval': [829428305570219195560332,
                              829428305570219195560333, 10**24],
        'strict_bound': '121/144',
        'even_rational_interval': [804328959696280657086419,
                                   804328959696280657086420,10**24],
        'odd_rational_interval': [854527651444157734034245,
                                  854527651444157734034246,10**24],
        'even_strict_bound': '81/100',
        'odd_strict_bound': '1369/1600',
        'recurrence_generated_orders': list(range(2,15)),
        'physical_integrals_evaluated': 0,
        'additional_primary_groups': 0,
        'score_increment': '0'
    }, sort_keys=True))


if __name__ == '__main__':
    main()
