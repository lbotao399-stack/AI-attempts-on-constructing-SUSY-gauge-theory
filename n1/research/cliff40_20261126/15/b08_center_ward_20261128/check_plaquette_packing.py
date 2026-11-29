"""Exact checks for the positive Wilson link integration and small-action bound."""

from fractions import Fraction
from itertools import combinations, product
from math import factorial, prod

import sympy as sp


PARITY_EDGES = {(2, 0), (6, 3), (11, 2), (0, 2), (8, 1), (5, 1), (12, 0), (1, 3)}


def selected(site, axis, translate=0):
    return ((site ^ translate) & ~(1 << axis), axis) in PARITY_EDGES


def check_faces():
    for site, (i, j) in product(range(16), combinations(range(4), 2)):
        face = ((site, i), (site, j), (site ^ (1 << i), j), (site ^ (1 << j), i))
        for translate in (0, 3, 5, 6):
            assert sum(selected(x, axis, translate) for x, axis in face) == 1
    for site, axis in product(range(16), range(4)):
        assert sum(selected(site, axis, t) for t in (0, 3, 5, 6)) == 1

    for side in (5, 7):
        flags = set()
        for site in product(range(side-1), repeat=4):
            parity = sum((v % 2) << i for i, v in enumerate(site))
            for axis in range(4):
                if site[axis] < side-2 and selected(parity, axis):
                    flags.add((site, axis))
        assert len(flags) == (side-2)*(side-1)**3
        for site in product(range(side), repeat=4):
            def neighbor(axis):
                return tuple((v+1) % side if i == axis else v for i, v in enumerate(site))
            for i, j in combinations(range(4), 2):
                face = ((site, i), (site, j), (neighbor(i), j), (neighbor(j), i))
                assert sum(edge in flags for edge in face) <= 1


def check_angular_rule():
    # Average over signs first. The three cyclic placements each have weight 1/3.
    phi = (1+sp.sqrt(5))/2
    radius_squared = 1+phi**2
    base = (0, 1, phi)
    for powers in product(range(6), repeat=3):
        total = sum(powers)
        if total > 5:
            continue
        if any(n % 2 for n in powers):
            for j in range(3):
                total_at_placement = sum(
                    prod((vertex[(i+j) % 3])**n for i, n in enumerate(powers))
                    for s, t in product((-1, 1), repeat=2)
                    for vertex in [(0, s, t*phi)]
                )
                assert sp.expand(total_at_placement) == 0
            continue
        average = sum(prod(base[(i+j) % 3]**n for i, n in enumerate(powers))
                      for j in range(3))/(3*radius_squared**(total//2))
        exact = prod(sp.factorial2(n-1) for n in powers)/sp.factorial2(total+1)
        assert sp.simplify(average-exact) == 0


def radial_bounds(powers, strength, last=480):
    """Unnormalized Haar moment times exp(strength*q0), with rational endpoints."""
    a, *axis = powers
    if any(n % 2 for n in axis):
        return Fraction(), Fraction()
    n = a % 2
    degree = sum(powers)+n
    numerator = prod(prod(range(k-1, 0, -2)) for k in (a+n, *axis))
    term = Fraction(numerator, prod(range(4, degree+3, 2)))*strength**n/factorial(n)
    partial = term
    while n+2 <= last:
        term *= Fraction((a+n+1)*strength**2, (n+1)*(n+2)*(4+n+sum(powers)))
        partial += term
        n += 2
    ratio = Fraction(strength**2, (n+1)*(n+2))
    assert ratio < 1
    return partial, partial+term*ratio/(1-ratio)


def check_tilted_moments():
    # The signed two-copy test uses R_11=q0²+q1²−q2²−q3² in the staple frame.
    for z in (0, 2, 24):
        vacuum_lo, vacuum_hi = radial_bounds((0, 0, 0, 0), z, 140)
        scalar_lo, scalar_hi = radial_bounds((1, 0, 0, 0), z, 140)
        square_lo, square_hi = radial_bounds((2, 0, 0, 0), z, 140)
        assert 3*scalar_lo <= z*(vacuum_hi-square_lo)
        assert 3*scalar_hi >= z*(vacuum_lo-square_hi)
        if z:
            assert 1-scalar_hi/vacuum_lo > Fraction(3, 3+2*z)
        else:
            assert vacuum_lo == vacuum_hi == 1 and square_lo == square_hi == Fraction(1, 4)
        axis_lo, axis_hi = radial_bounds((0, 2, 0, 0), z, 140)
        rot_lo = (square_lo-axis_hi)/vacuum_hi
        rot_hi = (square_hi-axis_lo)/vacuum_lo
        if z:
            assert 0 < rot_lo <= rot_hi < Fraction(z, z+4)
        else:
            assert rot_lo == rot_hi == 0

    # A nonzero signed channel is retained after averaging the same quaternion.
    def expected_uniform(powers):
        lo, hi = radial_bounds(powers, 0, 4)
        assert lo == hi
        return lo
    diagonal_square = sum((1 if i < 2 else -1)*(1 if j < 2 else -1)
                          * expected_uniform(tuple(2*(int(k == i)+int(k == j))
                                                   for k in range(4)))
                          for i, j in product(range(4), repeat=2))
    assert diagonal_square == Fraction(1, 3)


def check_physical_bounds():
    assert 13*2592 < 16*2591
    # ln 2 > 2/3 by its positive atanh series. ln N <= N, ln 2 <= 1.
    # For N>=36 and both observables, 29+6N <= N^4/2.
    assert 2*(29+6*36) <= 36**4
    assert Fraction(3, 2)-3*Fraction(2, 3) <= -Fraction(1, 2)
    for side, count in ((36, 1679616), (39, 2030264), (42, 3111696)):
        actual = side**4 if side % 2 == 0 else (side-2)*(side-1)**3
        assert actual == count


if __name__ == "__main__":
    check_faces()
    check_angular_rule()
    check_tilted_moments()
    check_physical_bounds()
    print("Four exact parity packings, periodic seams, 56 angular moments, tilted Haar bounds,")
    print("the surviving two-spin moment and the full-cap small-action error constants passed.")
