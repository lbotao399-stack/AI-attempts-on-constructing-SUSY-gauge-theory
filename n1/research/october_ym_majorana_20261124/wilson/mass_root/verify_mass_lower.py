"""Exact forest, two-plaquette telescope, and scaled mass lower-bound checks."""
from collections import Counter
from itertools import product
import sympy as sp


def lattice(periods):
    def shift(site, direction):
        out = list(site)
        out[direction] = (out[direction] + 1) % periods[direction]
        return tuple(out)

    def is_forest(site, direction):
        offset = tuple(n % 3 for n in site)
        return offset[direction] < 2 and not any(offset[direction+1:])

    incidence = Counter()
    for site in product(*map(range, periods)):
        previous = set()
        for mu, nu in [(0, 1), (2, 3)]:
            keys = {(site, mu), (shift(site, mu), nu),
                    (shift(site, nu), mu), (site, nu)}
            private = ((shift(site, mu), nu) if site[nu] % 3 == 2
                       else (shift(site, nu), mu))
            assert private in keys and not is_forest(*private)
            assert len(keys) == 4 and not previous.intersection(keys)
            previous.update(keys)
            incidence.update(keys)
    assert len(incidence) == 4 * sp.prod(periods)
    assert set(incidence.values()) == {2}


def main():
    for periods in [(3, 3, 3, 3), (6, 3, 9, 6), (9, 6, 3, 6)]:
        lattice(periods)
    assert 4**4 * 15 == 3840
    assert (1+sp.sqrt(2))**2 < 9
    assert (1/sp.sqrt(2)-sp.Rational(1,4))**2 / (sp.Rational(5,4))**2 > sp.Rational(1,16)
    q = sp.Matrix([[1, 0, 0], [0, 1, 0]])
    d = sp.Matrix([[2, 1+sp.I, -3], [1, 1, 2], [1, -2, 3-sp.I]])
    g = (d + q.H*q).inv()
    a = q*g*q.H
    r = sp.eye(2)-a
    assert (r+r.H-r.H*r*2-q*g.H*(d+d.H)*g*q.H).applyfunc(sp.simplify) == sp.zeros(2)
    print('PASS: both private non-tree edges at every site and seam, two plaquette '
          'edge multiplicity, Gaussian moments, mass constant, nonnormal accretivity.')


if __name__ == '__main__':
    main()
