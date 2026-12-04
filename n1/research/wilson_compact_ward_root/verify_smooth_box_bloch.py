"""Enclose the complete flat Wilson fiber at four block momenta by rational arithmetic."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import ceil, factorial, floor, prod

SIDE = 50
MASS = Fraction(1, 2592)


def atan_bounds(inverse, terms):
    x = Fraction(1, inverse)
    partial = sum((-1)**j*x**(2*j + 1)/(2*j + 1) for j in range(terms))
    next_term = (-1)**terms*x**(2*terms + 1)/(2*terms + 1)
    return min(partial, partial + next_term), max(partial, partial + next_term)


def cosine_sum(x, last):
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(last + 1))


def plaquette_symbols():
    # Machin's pi/4=4 atan(1/5)-atan(1/239); all angles are in (0,pi).
    lo5, hi5 = atan_bounds(5, 18)
    lo239, hi239 = atan_bounds(239, 6)
    pi_lo, pi_hi = 16*lo5 - 4*hi239, 16*hi5 - 4*lo239
    scale = 10**14
    intervals = []
    for odd in range(1, SIDE, 2):
        lo = 1 - cosine_sum(pi_lo*odd/SIDE, 14)
        hi = 1 - cosine_sum(pi_hi*odd/SIDE, 13)
        intervals.append((Fraction(floor(scale*lo), scale), Fraction(ceil(scale*hi), scale)))
    assert intervals[0][0] > MASS and intervals[-1][1] < 2
    return intervals


def corner_bounds(axes, intervals):
    lower = upper = 0
    rounding = 10**21
    for indices in combinations_with_replacement(range(len(intervals)), axes):
        multiplicity = factorial(axes)//prod(factorial(c) for c in Counter(indices).values())
        low, high = zip(*(intervals[i] for i in indices))
        def squared_symbol(entries):
            cross = sum(x*y for j, x in enumerate(entries) for y in entries[j+1:])
            return MASS**2 + 2*(1-MASS)*sum(entries) + 2*cross
        factor = multiplicity * Fraction(4, SIDE**2)**axes
        term_lo = factor*(sum(low)-MASS)/(prod(high)*squared_symbol(high))
        term_hi = factor*(sum(high)-MASS)/(prod(low)*squared_symbol(low))
        lower += floor(rounding*term_lo)
        upper += ceil(rounding*term_hi)
    low, high = Fraction(lower, rounding), Fraction(upper, rounding)
    return 1/(1+2*MASS*high), 1/(1+2*MASS*low)


def main():
    intervals = plaquette_symbols()
    lower_endpoints = (999676254858, 999641257228, 999631410009, 999627885719)
    for axes, expected in enumerate(lower_endpoints, start=1):
        lo, hi = corner_bounds(axes, intervals)
        assert hi-lo < Fraction(1, 10**12)
        if axes == 1:
            w = 1-MASS
            compressed = sum((1-Fraction(2*j,SIDE))*w**(SIDE-1-j)
                             for j in range(SIDE))/(1+w**SIDE)
            assert lo <= 1/(1+2*MASS*compressed) <= hi
        endpoints = floor(lo*10**12), ceil(hi*10**12)
        assert endpoints == (expected, expected + 1)
        print(axes, "pi coordinates; cutoff x 10^12 in", *endpoints)


if __name__ == "__main__":
    main()
