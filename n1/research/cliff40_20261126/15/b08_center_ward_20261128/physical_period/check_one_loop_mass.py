"""Enclose the scalar Wilson self-energy coefficient by exact positive quadrature."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from math import isqrt
import argparse


SCALE = 2**52


def ceil_div(a, b):
    return -(-a//b)


def pi_bounds():
    def atan_inverse(k):
        total = sum(F((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(24))
        return total, total+F(1, 49*k**49)
    a, b = atan_inverse(5)
    c, d = atan_inverse(239)
    return 16*a-4*d, 16*b-4*c


def cosine_bounds(n):
    if n == 1:
        return [(SCALE, SCALE), (-SCALE, -SCALE)]
    half = cosine_bounds(n//2)
    positive = []
    for i, (lo, hi) in enumerate(half):
        if i == n//2:
            positive.append((0, 0))
        else:
            a = isqrt((SCALE+lo)*SCALE//2)
            b = isqrt(ceil_div((SCALE+hi)*SCALE, 2))+1
            positive.append((a, min(SCALE, b)))
    return positive+[(-b, -a) for a, b in positive[-2::-1]]


def quadrature_nodes(n):
    cos = cosine_bounds(n)
    knots = [(SCALE-hi, SCALE-lo) for lo, hi in cos]
    sin = [cos[abs(n//2-j)] for j in range(n+1)]
    pi_lo, pi_hi = pi_bounds()
    upper_means = []
    upper_weights = [0]*(n+1)
    for j, ((left_lo, left_hi), (right_lo, right_hi)) in enumerate(zip(knots, knots[1:])):
        integral_cos = [n*x/p for x in (sin[j+1][0]-sin[j][1], sin[j+1][1]-sin[j][0])
                        for p in (pi_lo, pi_hi)]
        mean_lo = max(left_lo, SCALE-max(integral_cos))
        mean_hi = min(right_hi, SCALE-min(integral_cos))
        assert right_lo > left_hi and mean_lo <= mean_hi
        upper_means.append(ceil_div(mean_hi.numerator, mean_hi.denominator))
        # Linear interpolation in v=1-cos(k) bounds a convex function from above.
        right_weight_lo = max(F(0), F(mean_lo-left_hi, right_hi-left_lo))
        right_weight_hi = min(F(1), F(mean_hi-left_lo, right_lo-left_hi))
        assert 0 <= right_weight_lo <= right_weight_hi <= 1
        for i, weight in [(j, 1-right_weight_lo), (j+1, right_weight_hi)]:
            val = SCALE*weight
            upper_weights[i] += ceil_div(val.numerator, val.denominator)
    return upper_means, [lo for lo, hi in knots], upper_weights


def integrand(a, b, c, upper):
    total = a+b+c
    pairs = a*b+b*c+a*c
    kinetic = 2*total
    wilson = 2*(total*SCALE+pairs)
    def term(numerator, radicand):
        assert radicand > 0
        root = isqrt(radicand)
        if upper:
            return ceil_div(numerator, root)
        return numerator//(root+(root*root < radicand))
    return (term(2*SCALE**2, kinetic*(kinetic+4*SCALE))+
            term(4*SCALE**3, wilson*(wilson+4*SCALE*(SCALE+total))))


def symmetric_slice(nodes, weights, upper, offset, stride):
    value = 0
    for k in range(offset, len(nodes), stride):
        c = nodes[k]
        for j in range(k+1):
            b = nodes[j]
            for i in range(j+1):
                if upper and i == j == k == 0:
                    continue
                copies = 1 if i == k else 3 if i == j or j == k else 6
                value += copies*weights[i]*weights[j]*weights[k]*integrand(nodes[i], b, c, upper)
    return value


def symmetric_sum(nodes, weights, upper, pool, workers):
    if pool is None:
        return symmetric_slice(nodes, weights, upper, 0, 1)
    pieces = [pool.submit(symmetric_slice, nodes, weights, upper, i, workers)
              for i in range(workers)]
    return sum(piece.result() for piece in pieces)


def check(n, pool, workers):
    assert n>=2 and n & (n-1) == 0
    means, knots, weights = quadrature_nodes(n)
    lower = F(symmetric_sum(means, [1]*n, False, pool, workers), SCALE*n**3)
    # The sole cell with a zero vertex costs <= 9/(4 n^2).
    # The other finite vertex contributions of that cell can be kept in an upper sum.
    upper = F(symmetric_sum(knots, weights, True, pool, workers), SCALE**4*n**3) + F(9,4*n**2)
    assert F(9,20) < lower < upper
    print(f"n={n}: {10**7*lower//1} < 10^7 times coefficient < {ceil_div(10**7*upper.numerator, upper.denominator)}")
    return lower, upper


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=128)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("workers must be positive")
    if args.workers == 1:
        check(args.n, None, 1)
    else:
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            check(args.n, pool, args.workers)
