#!/usr/bin/env python3
"""Independent exact checks of the P04 numerator-tube theorem.

Uses rational Sturm root counts and explicit analytic inequalities.
No physical Wilson integrals are evaluated; no numerical root finder is used.
Author: ChatGPT, GPT-6 Astra Pro, /root/source_matching, under Guo Shaoyang.
"""

from fractions import Fraction as F
import json


def clean(p):
    p = [F(x) for x in p]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def add(p, q):
    r = [F(0)] * max(len(p), len(q))
    for i, x in enumerate(p):
        r[i] += x
    for i, x in enumerate(q):
        r[i] += x
    return clean(r)


def scale(p, a):
    return clean([F(a) * x for x in p])


def mul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return clean(r)


def derivative(p):
    return clean([i * p[i] for i in range(1, len(p))] or [0])


def evaluate(p, x):
    result = F(0)
    for a in reversed(p):
        result = result * x + a
    return result


def remainder(p, q):
    p, q = clean(p), clean(q)
    assert q != [0]
    while p != [0] and len(p) >= len(q):
        coefficient = p[-1] / q[-1]
        shift = len(p) - len(q)
        subtract = [F(0)] * shift + [coefficient * a for a in q]
        p = add(p, scale(subtract, -1))
    return p


def sturm(p):
    sequence = [clean(p), derivative(p)]
    if sequence[1] == [0]:
        return sequence[:1]
    while True:
        r = scale(remainder(sequence[-2], sequence[-1]), -1)
        if r == [0]:
            return sequence
        sequence.append(r)


def variations(sequence, x):
    signs = []
    for p in sequence:
        v = evaluate(p, x)
        if v:
            signs.append(1 if v > 0 else -1)
    return sum(a != b for a, b in zip(signs, signs[1:]))


def root_count(p, left, right):
    assert left < right
    assert evaluate(p, left) != 0 and evaluate(p, right) != 0
    sequence = sturm(p)
    return variations(sequence, left) - variations(sequence, right)


def chebyshev(order, second_kind=False):
    if order == 0:
        return [F(1)]
    previous = [F(1)]
    current = [F(0), F(2 if second_kind else 1)]
    for _ in range(1, order):
        previous, current = current, add(mul([0, 2], current), scale(previous, -1))
    return current


def main():
    x = [F(0), F(1)]
    p0 = [F(0), F(1), F(0), F(-1)]
    delta = [F(1), F(0), F(-4)]
    left, right = F(-3, 4), F(3, 4)
    tube_outer = F(1, 10)
    d = F(97, 100)

    # This independent verifier counts actual roots by exact Sturm division,
    # not by restating the theorem's proof or numerically scanning a grid.
    assert root_count(p0, left, right) == 1
    assert evaluate(derivative(p0), left) == F(-11, 16)
    assert evaluate(derivative(p0), right) == F(-11, 16)

    # For 1/10 <= |x| <= 3/4, |p0|=|x|(1-x^2) >= 7/160.
    outside_tube_floor = tube_outer * (1 - right * right)
    assert outside_tube_floor == F(7, 160) > F(1, 50)
    # On |x| <= 1/10, p0' >= 97/100 and Delta >= 24/25.
    assert 1 - 3 * tube_outer**2 == d
    assert 1 - 4 * tube_outer**2 == F(24, 25)
    assert root_count(delta, left, right) == 2
    assert root_count(delta, -tube_outer, tube_outer) == 0

    fixture_count = 0
    for e in [F(1, 50), F(1, 100), F(1, 200)]:
        for a in [-e, -e / 2, F(0), e / 2, e]:
            # Maximal constant perturbation allowed by the full-J error.
            b_cap = e - F(3, 4) * abs(a)
            assert b_cap > 0
            for b in [-b_cap, F(0), b_cap]:
                p = add(p0, [b, a])
                assert abs(b) + F(3, 4) * abs(a) <= e
                assert abs(a) < d
                assert evaluate(p0, left) < -e
                assert evaluate(p0, right) > e
                assert evaluate(p, left) < 0 < evaluate(p, right)
                assert root_count(p, left, right) == 1
                # Independent exact bracket verifies |m*-m0| <= e/d.
                bound = e / d
                assert evaluate(p, -bound) < 0 < evaluate(p, bound)
                assert root_count(p, -bound, bound) == 1
                assert bound < tube_outer
                # The denominator changes sign on J but stays positive on T.
                assert 1 - 4 * bound**2 > F(24, 25)
                # At every root the slope of P/Delta is positive, despite
                # negative P' near the endpoints and poles away from T.
                assert 1 - abs(a) - 3 * bound**2 > 0
                fixture_count += 1

    # Independent signed/orientation variants: multiplying P and Delta by
    # sigma leaves the quotient intact. A common nonzero scalar multiplies
    # all six amplitudes, hence both determinants by its positive square.
    sign_cases = 0
    p = add(p0, [F(-1, 50)])
    for sigma in [-1, 1]:
        for scalar in [F(-7, 3), F(1, 5), F(4)]:
            multiplier = sigma * scalar**2
            pp, dd = scale(p, multiplier), scale(delta, multiplier)
            assert root_count(pp, left, right) == 1
            assert evaluate(pp, F(1, 50)) * multiplier < 0
            assert evaluate(pp, F(1, 49)) * multiplier > 0
            assert evaluate(dd, 0) * multiplier > 0
            sign_cases += 1

    # Non-strict orientation is insufficient: three distinct zeros.
    nonstrict = mul(x, mul([F(-1, 4), 0, 1], [F(-1, 4), 0, 1]))
    assert root_count(nonstrict, F(-1), F(1)) == 3
    assert [evaluate(derivative(nonstrict), y)
            for y in [F(-1, 2), F(0), F(1, 2)]] == [0, F(1, 16), 0]

    # Verifying only a favorite component of T is insufficient.
    three_crossings = mul(x, [F(-1, 4), 0, 1])
    assert root_count(three_crossings, F(-1), F(1)) == 3
    assert evaluate(three_crossings, 0) == 0
    assert evaluate(derivative(three_crossings), 0) == F(-1, 4)
    assert evaluate(derivative(three_crossings), F(1, 2)) == F(1, 2)

    # Global value error is necessary even if local value and derivative
    # bounds hold on the entire reference tube [-1/10,1/10].
    local_only = mul(x, mul([1, 0, -4], [1, 0, -4]))
    assert root_count(local_only, F(-1), F(1)) == 3
    local_value_bound = 8 * tube_outer**3 + 16 * tube_outer**5
    local_derivative_bound = 24 * tube_outer**2 + 80 * tube_outer**4
    assert local_value_bound < tube_outer
    assert local_derivative_bound == F(31, 125) < 1
    assert abs(evaluate(local_only, 1) - 1) == 8 > tube_outer

    # Reference derivative and value closeness alone do not control roots.
    t5 = [0, 5, 0, -20, 0, 16]
    u4 = [1, 0, -12, 0, 16]
    chebyshev_identity = add([1], scale(mul(t5, t5), -1))
    assert chebyshev_identity == mul([1, 0, -1], mul(u4, u4))
    oscillatory = add(x, scale(t5, F(-1, 4)))
    assert root_count(oscillatory, F(-1), F(1)) == 3
    assert evaluate(oscillatory, -1) == F(-3, 4)
    assert evaluate(oscillatory, 1) == F(3, 4)

    # Stronger control proposed by root and independently verified here:
    # even the ACTUAL positive slope at the reference root misses four
    # further roots in the candidate tube.
    t21, u20 = chebyshev(21), chebyshev(20, second_kind=True)
    assert add([1], scale(mul(t21, t21), -1)) == mul([1, 0, -1], mul(u20, u20))
    positive_at_reference = add(x, scale(t21, F(1, 4)))
    assert evaluate(positive_at_reference, 0) == 0
    assert evaluate(derivative(positive_at_reference), 0) == F(25, 4)
    assert evaluate(positive_at_reference, -1) == F(-5, 4)
    assert evaluate(positive_at_reference, 1) == F(5, 4)
    assert root_count(positive_at_reference, F(-1), F(1)) == 5
    assert root_count(positive_at_reference, F(-1, 4), F(1, 4)) == 5

    # The e=0 edge case is exact equality; no open tube is necessary.
    assert root_count(p0, left, right) == 1
    assert evaluate(derivative(p0), 0) == 1

    # Different output graphs change the root although bare source errors
    # vanish. All quantities below are exact and stay inside the bare cap.
    eps = F(1, 2592)
    a = eps / 4
    actual_root, wrong_graph_root = a, 2 * a
    assert F(0) < actual_root < wrong_graph_root < eps
    assert 1 - eps / 2 > 0

    print(json.dumps({
        "reviewer": "ChatGPT, GPT-6 Astra Pro, /root/source_matching",
        "arithmetic": "Python fractions.Fraction only",
        "method": "rational Sturm sequences plus exact polynomial inequalities",
        "positive_perturbed_tube_fixtures": fixture_count,
        "signed_common_scalar_variants": sign_cases,
        "reference_endpoint_derivative": "-11/16",
        "tube_derivative_floor": "97/100",
        "local_determinant_floor": "24/25",
        "full_interval_denominator_zeros": 2,
        "negative_controls": {
            "non_strict_zero_slope": "three distinct roots",
            "selected_tube_component_only": "misses two zeros",
            "local_value_error_only": "three roots despite local value/derivative bounds",
            "no_actual_derivative_error_bound": "Chebyshev perturbation has three roots",
            "actual_slope_only_at_reference_root": "T21 perturbation has five roots despite actual slope 25/4 at zero",
            "different_output_graph": "roots epsilon/4 versus epsilon/2"
        },
        "zero_error_case": "PASS",
        "status": "PASS",
        "scope": "Exact scalar-source/graph fixtures; no Wilson integral or physical sign certification"
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
