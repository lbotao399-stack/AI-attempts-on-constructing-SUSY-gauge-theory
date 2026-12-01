"""Enclose the one-site Wilson clover covariance of the lattice Maxwell limit."""
from fractions import Fraction
from math import comb


def combine(left, right):
    # Constant terms in independent momentum directions, via the binomial theorem.
    result = []
    for n in range(len(left)):
        choose = 1
        total = 0
        for k in range(n + 1):
            total += choose * left[k] * right[n-k]
            choose = choose * (n-k) // (k+1)
        result.append(total)
    return result


def enclosure(order):
    def coefficients(extra):
        return [comb(2*(n+extra), n+extra) for n in range(order+2)]

    plain, one, two = [coefficients(extra) for extra in (0, 1, 2)]
    last_axes = combine(plain, plain)
    returns = combine(last_axes, last_axes)
    first_mark = combine(combine(one, one), last_axes)
    second_mark = combine(combine(two, one), last_axes)
    # c_i=(2+e^{ik_i}+e^{-ik_i})/4 and T=sum_i c_i/4.
    partial = Fraction(0)
    for n in range(order):
        partial += Fraction(4*first_mark[n]-second_mark[n], 128*16**n)
    at_end = Fraction(returns[order], 16**order)
    at_next = Fraction(returns[order+1], 16**(order+1))
    upper = partial + at_end/2
    return upper - 2*(at_end-at_next), upper


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    lo, hi = enclosure(1024)
    scale = 10**12
    assert 85_581_968_929 < scale*lo <= scale*hi < 85_581_974_969
    print("85581968929 < 10^12 times the limiting variance < 85581974969")
    assert Fraction(1, 14) < lo <= hi < Fraction(1, 4)
    assert hi-lo < Fraction(6040, scale)
