"""Exact checks of antiperiodic inverse powers and thermal winding probabilities."""
from fractions import Fraction
from math import comb


def convolution(left, right):
    """Multiply temporal shift polynomials modulo T**N + 1."""
    period = len(left)
    result = [0] * period
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[(i+j) % period] += x*y if i+j < period else -x*y
    return result


def taylor_arc(period, exponent, d, order):
    """Formal power-series division in the dimensionless insertion parameter."""
    a = 1-d

    def power(n, i):
        return comb(n, i)*a**(n-i)*d**i if i <= n else 0

    coefficients = []
    for i in range(order+1):
        value = power(exponent, i)
        value -= sum(power(period, j)*coefficients[i-j] for j in range(1, i+1))
        coefficients.append(value/(1+a**period))
    return sum(coefficients)


def binomial_lower_tail(trials, probability, threshold):
    return sum(comb(trials, i)*probability**i*(1-probability)**(trials-i)
               for i in range(min(trials, threshold)+1))


def check_period(period, d, order):
    j = period//3
    a = 1-d
    identity = [1]+[0]*(period-1)
    original = [a, -1]+[0]*(period-2)
    inverse = [a**(period-1-i)/(1+a**period) for i in range(period)]
    assert convolution(original, inverse) == identity
    term = list(inverse)
    partial = [0]*period
    for k in range(order+1):
        partial = [p+t for p, t in zip(partial, term, strict=True)]
        for clock in (j-1, j, j+1):
            long_arc = taylor_arc(period, period-clock-1, d, k)
            short_arc = taylor_arc(period, clock-1, d, k)
            assert (partial[clock], partial[period-clock]) == (long_arc, short_arc)
            # The backward shift has the opposite seam sign at this clock.
            assert 6*(partial[period-clock]-partial[clock]) == 6*(short_arc-long_arc)
        residual = [i-v for i, v in zip(identity, convolution([1, -1]+[0]*(period-2), partial), strict=True)]
        assert residual == [-d*t for t in term]
        term = [-d*v for v in convolution(inverse, term)]
    # An even and the next odd partial winding sum bracket the exact Taylor sum.
    for n in (j-1, period-j-1):
        sums = [binomial_lower_tail(n+l*period, d, order) for l in range(20)]
        upper = sum((-1)**l*v for l, v in enumerate(sums[:-1]))
        lower = upper-sums[-1]
        assert lower < taylor_arc(period, n, d, order) < upper


if __name__ == '__main__':
    for period in (9, 12, 18, 24):
        for d in (Fraction(1, 8), Fraction(2, 7)):
            check_period(period, d, 9)
    period, d = 768, Fraction(1, 8)
    clock = period//3
    plateau = period//2//8
    def arc_interval(n, k):
        terms = [binomial_lower_tail(n+l*period, d, k) for l in range(4)]
        upper = terms[0]-terms[1]+terms[2]
        return upper-terms[3], upper

    def scalar_interval(j, k):
        short = arc_interval(j-1, k)
        long = arc_interval(period-j-1, k)
        return 6*(short[0]-long[1]), 6*(short[1]-long[0])

    lower, upper = scalar_interval(clock, plateau)
    assert Fraction(29, 5) < lower <= upper < 6
    edge = clock//8
    left = scalar_interval(clock-1, edge)
    right = scalar_interval(clock+1, edge)
    assert -48 < period*(right[0]-left[1])/2 <= period*(right[1]-left[0])/2 < -36
    print('8 exact temporal inverse and winding replays; N=768 plateau and edge bounds passed.')
