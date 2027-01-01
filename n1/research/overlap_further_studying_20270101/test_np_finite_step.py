"""Algebraic checks on a Wick return and the elevated input trick."""
import math
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


@lru_cache(None)
def moment(k, covariance):
    if k < 2:
        return Q(1-k)
    return (k-1)*covariance*moment(k-2, covariance)


def binom(n, k):
    if 0 <= k <= n:
        return math.comb(n, k)
    return 0


def wick(n, variance):
    return {k: binom(n, k)*moment(n-k, -variance) for k in range(n+1) if (n-k) % 2 == 0}


def coeff(n, arity, power, mean, fine, noise, coarse):
    # Multiply a fine Wick insertion by a noise monomial of degree arity,
    # take the conditional moment, read the coefficient of coarse Wick(power).
    return sum(c*binom(k, i)*mean**i*moment(k-i+arity, noise)
               *binom(i, power)*moment(i-power, coarse)
               for k, c in wick(n, fine).items()
               for i in range(power, k+1))


def test_wick():
    count = 0
    for a, noise, coarse in ((Q(2, 5), Q(3, 7), Q(1, 9)),
                             (Q(-2, 3), Q(2, 11), Q(5, 6))):
        fine = a*a*coarse+noise
        for n, arity in product(range(12), range(7)):
            for out in range(n+1):
                k = n-out
                got = coeff(n, arity, out, a, fine, noise, coarse)
                want = Q(0)
                if k <= arity:
                    want = (binom(n, k)*math.perm(arity, k)*noise**k
                            *moment(arity-k, noise)*a**out)
                assert got == want
                count += 1
    return count


def test_elevation():
    tests = 0
    for m, gap, s, v in product(range(9), range(1, 17), range(1, 5), (2, -1, 5)):
        n0 = max(m, (gap+2*s-1)//(2*s))
        n1 = n0+m
        coeffs = [Q((k+1)**3-7, k+3) for k in range(m+1)]
        t = v**(2*s)
        values = []
        for n in range(n0, n1+1):
            assert 2*s*n >= gap
            val = sum(binom(n, i)*t**(n-i)*c for i, c in enumerate(coeffs))
            values.append(t**(n1-n)*val)
        # Lagrange evaluation at n=0 after clearing all powers.
        got = Q(0)
        for i, y in enumerate(values, n0):
            got += y*math.prod(Q(-j, i-j) for j in range(n0, n1+1) if j != i)
        assert got == coeffs[0]*t**n1
        tests += 1
    return tests


if __name__ == "__main__":
    print("Free Wick extraction and high jet tests", test_wick(), test_elevation())
