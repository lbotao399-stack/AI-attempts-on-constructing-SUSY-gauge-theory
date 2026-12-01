"""Exact finite enclosures for the short-lag reconstruction of a thermal Ward fit."""

from fractions import Fraction
from math import comb


def weight(power, degree):
    return Fraction((1 if degree == 0 else 2) * comb(2 * power, power - degree),
                    4**power)


def polynomial(power, degree):
    """Monomial coefficients after truncating x^power in T_j(2x-1)."""
    if not 0 <= degree <= power:
        raise ValueError("Require 0 <= degree <= power")
    result = [Fraction(0)] * (degree + 1)
    previous, current = [], [1]
    for j in range(degree + 1):
        coefficient = weight(power, j)
        for i, value in enumerate(current):
            result[i] += coefficient * value
        if j == degree:
            break
        if j == 0:
            following = [-1, 2]
        else:
            following = [0] * (len(current) + 1)
            for i, value in enumerate(current):
                following[i] -= 2 * value
                following[i + 1] += 4 * value
            for i, value in enumerate(previous):
                following[i] -= value
        previous, current = current, following
    return result


def remainder(power, horizon, degree):
    if not 0 <= degree <= power < horizon:
        raise ValueError("Require 0 <= degree <= power < horizon")
    if degree == power:
        return Fraction(0), Fraction(0)
    tail = 1 - sum(weight(power, i) for i in range(degree + 1))
    return tail, weight(power, degree + 1) / weight(horizon, degree + 1)


def truncation(power, horizon, degree, rescaled):
    coefficients = polynomial(power, degree)
    tail, ratio = remainder(power, horizon, degree)
    cutoff = 1 + Fraction(degree**2, horizon**2) if rescaled else Fraction(1)
    # Substitute x/cutoff and restore the leading monomial x^power.
    coefficients = [c * cutoff**(power - j) for j, c in enumerate(coefficients)]
    return coefficients, cutoff**power * tail, cutoff**(power - horizon) * ratio, cutoff


def interval(center, error):
    return center - error, center + error


def add(left, right):
    return left[0] + right[0], left[1] + right[1]


def subtract(left, right):
    return left[0] - right[1], left[1] - right[0]


def multiply(left, right):
    corners = [x * y for x in left for y in right]
    return min(corners), max(corners)


def centered(later, earlier):
    return tuple(Fraction(value, 2) for value in subtract(later, earlier))


def physical_fit(plus, minus):
    """Input per spin: intervals for (p_sigma, G_EE-G_BB) at t-1,t,t+1."""
    dp, dq = [centered(plus[2][i], plus[0][i]) for i in range(2)]
    dm, dr = [centered(minus[2][i], minus[0][i]) for i in range(2)]
    numerator = subtract(multiply(dp, dr), multiply(dm, dq))
    det = add(multiply(plus[1][0], add(dm, dr)), multiply(minus[1][0], add(dp, dq)))
    return numerator, (-det[1], -det[0])


def enclose_cut(period, tilt, moments, bounds, degree, *, comparison_lag=None, rescaled=False):
    """moments[spin][j] holds (EE, Re EB, BB) of H_(3+j), spin order +,-.

    bounds gives rigorous upper bounds for the two operator norms of H_3 and H_v
    in each spin. All inputs are exact rationals; the output is in vacuum units.
    """
    if period < 36 or period % 3 or tilt <= 0 or degree < 0:
        raise ValueError("Invalid time geometry, degree, or exponential tilt")
    if any(bound < 0 for pair in bounds for bound in pair):
        raise ValueError("Operator norm bounds must be nonnegative")
    t = period // 3
    if comparison_lag is None:
        comparison_lag = period // 2 - 2
    if not t + 1 < comparison_lag <= period - 3:
        raise ValueError("Comparison lag must be separated and beyond the physical fit")
    horizon = comparison_lag - 3
    by_spin = [[], []]
    for time in (t - 1, t, t + 1):
        power = time - 3
        use_degree = min(degree, power)
        coefficients, tail, ratio, _ = truncation(power, horizon, use_degree, rescaled)
        scale = Fraction(1) / tilt**power
        for spin in range(2):
            rows = moments[spin]
            if len(rows) <= use_degree:
                raise ValueError("Missing short-lag Gram data")
            ee, eb, bb = (scale * sum(c * rows[j][i] for j, c in enumerate(coefficients))
                          for i in range(3))
            initial, midpoint = bounds[spin]
            error = scale * (tail * initial + ratio * midpoint)
            by_spin[spin].append((interval(ee + 2 * eb + bb, 2 * error),
                                  interval(ee - bb, 2 * error)))
    return physical_fit(*by_spin)


def check_polynomials():
    tests = 0
    points = [Fraction(i, 8) for i in range(17)] + [Fraction(3), Fraction(7)]
    for power in range(1, 18):
        horizon = power + 5
        assert polynomial(power, power) == [0] * power + [1]
        for degree in range(power + 1):
            for rescaled in (False, True):
                coefficients, tail, ratio, cutoff = truncation(power, horizon, degree, rescaled)
                assert sum(map(abs, coefficients)) <= cutoff**power * 6**degree
                for x in (*points, cutoff):
                    value = sum(c * x**i for i, c in enumerate(coefficients))
                    difference = x**power - value
                    if x <= cutoff:
                        assert -tail <= difference <= tail
                    if x >= cutoff:
                        assert 0 <= difference <= ratio * x**horizon
                    tests += 1
    return tests


def check_folded_ward():
    # Positive ordered transitions, with spin exchange in the reflected image.
    # These are rational transfer fixtures. The physical Wilson moments are open.
    frequencies = (Fraction(5, 6), Fraction(6, 7))
    vectors = (((1, 3), (-2, 1)), ((3, 1), (1, 2)))

    def gram(period, spin, time):
        entries = [Fraction(0)] * 3
        for mode, q in enumerate(frequencies):
            for direction, lag in ((spin, time), (1 - spin, period - time)):
                e, b = vectors[direction][mode]
                for i, number in enumerate((e * e, e * b, b * b)):
                    entries[i] += number * q**lag
        return entries

    sign_certificates = 0
    tests = 0
    for period in (36, 45, 60, 75, 90):
        t = period // 3
        for v in (period // 2 - 2, period - 3):
            for tilt in (Fraction(1), Fraction(2593, 2592)):
                moments, bounds, exact = [], [], []
                for spin in (0, 1):
                    rows = [[tilt**j * value for value in gram(period, spin, 3 + j)]
                            for j in range(t - 1)]
                    moments.append(rows)
                    bounds.append([tilt**(s - 3) * sum(gram(period, spin, s)[::2])
                                   for s in (3, v)])
                    projections = []
                    for s in (t - 1, t, t + 1):
                        ee, eb, bb = gram(period, spin, s)
                        projections.append((interval(ee + 2 * eb + bb, 0), interval(ee - bb, 0)))
                    exact.append(projections)
                truth = physical_fit(*exact)
                for degree in (0, (t - 2) // 2, t - 5, t - 2):
                    data = [rows[:degree + 1] for rows in moments]
                    for rescaled in (False, True):
                        enclosure = enclose_cut(period, tilt, data, bounds, degree,
                                                    comparison_lag=v, rescaled=rescaled)
                        for (lo, hi), (target, same) in zip(enclosure, truth):
                            assert lo <= target == same <= hi
                            if degree == t - 2:
                                assert lo == hi
                        if degree == t - 5 and all(lo * hi > 0 for lo, hi in enclosure):
                            sign_certificates += 1
                        tests += 1
    assert sign_certificates
    return tests, sign_certificates


if __name__ == "__main__":
    print("Rational two-interval polynomial checks:", check_polynomials())
    fits, certificates = check_folded_ward()
    print("Enclosed folded two-history fits:", fits)
    print("Both signs resolved with the three target lags withheld:", certificates)
