"""Exact Wilson Rayleigh quotients of a compactly supported charged test spinor."""

from fractions import Fraction as Q
from itertools import combinations, product


def profile(n, length):
    s = Q(n, length)
    if not 0 < s < 1:
        return Q(0), Q(0)
    value = 16*s**2*(1-s)**2
    # Logarithmic derivative with respect to the unscaled lattice coordinate.
    return value, 2*(1-2*s)/(length*s*(1-s))


def cayley(angle):
    half = angle/2
    return (1-half**2)/(1+half**2), 2*half/(1+half**2)


def quotients(length):
    norm = energy = wilson_norm = dirac_pair_norm = Q(0)
    for x in range(length+1):
        hx, px = profile(x, length)
        for y in range(length+1):
            hy, py = profile(y, length)
            v = hx*hy
            # For each j the phase is identical on the outgoing bond and
            # the incoming bond, since its angle depends on the other axis.
            cx, sx = cayley(-py)
            cy, sy = cayley(px)
            xp = profile(x+1, length)[0]*hy
            xm = profile(x-1, length)[0]*hy
            yp = hx*profile(y+1, length)[0]
            ym = hx*profile(y-1, length)[0]
            wx = 2*v-(cx*(xp+xm)+cy*(yp+ym))/2
            wy = -(sx*(xp-xm)+sy*(yp-ym))/2
            # Real and imaginary parts of (K_1 + i K_2)v.
            k_real = (cx*(xp-xm)-sy*(yp+ym))/2
            k_imag = (sx*(xp+xm)+cy*(yp-ym))/2
            norm += v*v
            energy += v*wx
            wilson_norm += wx**2+wy**2
            dirac_pair_norm += k_real**2+k_imag**2
    # Tensor the two disjoint planes. The two Clifford images and the
    # original spinor are mutually orthogonal.
    assert energy > 0
    w = 2*energy/norm
    d0_square = 2*(wilson_norm+dirac_pair_norm)/norm + 2*(energy/norm)**2
    return w, d0_square


def cube_interface(length):
    vertices = set(product(range(length+1), repeat=4))
    directions = tuple(range(4))

    def step(site, axis):
        return tuple(x+(i == axis) for i, x in enumerate(site))

    internal = {(site, axis) for site in vertices for axis in directions
                if step(site, axis) in vertices}
    mixed = 0
    for site in product(range(-1, length+1), repeat=4):
        for i, j in combinations(directions, 2):
            edges = {(site, i), (step(site, i), j), (step(site, j), i), (site, j)}
            mixed += bool(edges & internal) and not edges <= internal
    assert len(internal) == 4*length*(length+1)**3
    assert mixed == 24*length*(length+1)**2
    angles = [profile(n, length)[1] for n in range(length+1)]
    assert sum(a*a for a in angles) <= 16*sum(Q(1, n*n) for n in range(1, length))


def main():
    for length in (2, 3, 5):
        cube_interface(length)
    for length in (8, 12, 18, 24):
        w, d0_square = quotients(length)
        assert 8 < length**2*w < 100
        assert d0_square*length**4 < 150**2
        # Test both endpoints on the same prescribed scale before gauge integration.
        d = Q(256, length**2)
        for mass in (-d, d/2):
            assert mass**2 + 2*mass*w + d0_square < Q(4, 5)*d**2
    print('Cube interfaces at three lengths and exact two-plane Wilson quotients at four lengths passed.')


if __name__ == '__main__':
    main()
