"""Check Wilson character multipliers and directed Bessel-ratio inequalities."""

from fractions import Fraction as F
from math import factorial

from certify_bloch_gap import bessel_bounds


def coefficient(order, degree):
    if degree < order or (degree - order) % 2:
        return F(0)
    k = (degree - order) // 2
    return F(1, 2**degree * factorial(k) * factorial(order + k))


def check_normalization():
    count = 0
    for degree in range(25):
        # Coefficient of exp(s) from sum_h 2 h² I_h(s)/s.
        assert sum(2*h*h*coefficient(h, degree+1) for h in range(1, degree+2)) == F(1, factorial(degree))
        for d in range(1, 16):
            assert coefficient(abs(d-1), degree) - coefficient(d+1, degree) == 2*d*coefficient(d, degree+1)
            count += 1
    return count


def check_ratios():
    count = 0
    for x in (F(1, 8), F(1), F(91, 25), F(8), F(16), F(30)):
        values = [bessel_bounds(d, x, terms=90) for d in range(36)]
        for d in range(1, 34):
            lo = values[d+1][0] / values[d][1]
            hi = values[d+1][1] / values[d][0]
            following = values[d+2][1] / values[d+1][0]
            assert 0 < following < lo <= hi < 1
            # Equivalent to lo > sqrt(1+y²)-y, y=(d+1)/x.
            assert lo*lo + 2*(d+1)*lo/x > 1
            count += 1
    return count


if __name__ == "__main__":
    print("Wilson coefficient comparisons:", check_normalization())
    print("Directed rational Bessel-ratio comparisons:", check_ratios())
