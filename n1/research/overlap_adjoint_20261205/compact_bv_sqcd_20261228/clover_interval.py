"""Exact enclosures for the one-colour clover contact in local_covariance.md.

Only integers are used until the final division. The zero of the denominator
is handled by a polynomial residual of known sign, with no angular grid.
"""
from fractions import Fraction
from math import comb


def _times(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    result[i+j] += x*y
    return result


def _residual(k):
    """p = U_{k-1}^8 / k^8 and q = (1-p)/(1-r), with denominator k^8."""
    previous, current = [0], [1]
    for _ in range(1, k):
        next_poly = [0] + [2*x for x in current]
        for j, value in enumerate(previous):
            next_poly[j] -= value
        previous, current = current, next_poly
    p = current
    for _ in range(3):
        p = _times(p, p)
    q, carry = [], k**8
    for x in p:
        carry -= x
        q.append(carry)
    assert carry == 0
    return p, q


def _binomial_product(a, b):
    """Binomial convolution of two exponential generating functions."""
    if len(a) != len(b):
        raise ValueError("inconsistent moment orders")
    result = []
    for n in range(len(a)):
        c, total = 1, 0
        for j in range(n+1):
            total += c*a[j]*b[n-j]
            c = c*(n-j)//(j+1)
        result.append(total)
    return result


def enclose(k=96):
    """Return a pair of exact fractions bracketing kappa_F. k is any positive integer."""
    if type(k) is not int or k < 1:
        raise ValueError("expected a positive integer")
    p, q = _residual(k)
    d = len(p)  # reserve moment d for the residual with an extra power of r
    b = [comb(2*n, n) for n in range(d+3)]
    b0, b1, b2 = b[:-2], b[1:-1], b[2:]
    pair = _binomial_product(b0, b0)
    m00 = _binomial_product(pair, pair)
    m11 = _binomial_product(_binomial_product(b1, b1), pair)
    m21 = _binomial_product(_binomial_product(b2, b1), pair)
    # m_ij[n] = 16^n 4^(i+j) E[x1^i x2^j r^n].
    top = width = 0
    for n in range(d):
        top = 16*top + q[n]*(4*m11[n]-m21[n]) + 64*p[n]*m00[n]
        width = 16*width + 16*p[n]*(16*m00[n]-m00[n+1])
    denominator = 128*k**8 * 16**(d-1)
    if not 0 < width or top <= 0:
        raise ArithmeticError("bad residual or clover mean")
    return max(Fraction(1, 32), Fraction(top-width, denominator)), min(
        Fraction(1, 2), Fraction(top, denominator))


def outward(interval, digits=10):
    """Fixed-decimal endpoints rounded outwards with integer arithmetic."""
    if type(digits) is not int or digits < 1:
        raise ValueError("expected a positive number of decimal places")
    scale = 10**digits
    lo, hi = interval
    left, right = lo*scale//1, -((-hi)*scale//1)

    def fmt(x):
        n, m = divmod(abs(x), scale)
        return f"{'-' if x < 0 else ''}{n}.{m:0{digits}d}"

    return fmt(left), fmt(right)


if __name__ == "__main__":
    bounds = enclose()
    print("kappa_F in", outward(bounds, 15))
    print("3 kappa_F in", outward(tuple(3*x for x in bounds), 15))
