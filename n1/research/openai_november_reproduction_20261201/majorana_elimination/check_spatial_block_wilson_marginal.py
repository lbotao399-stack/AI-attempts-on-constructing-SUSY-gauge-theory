"""Exact spatial-block geometry, temporal Green matrix, and polarized mass graph."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def check_geometry(lengths):
    """Two adjacent cells of different lengths per direction, including the seam."""
    period = sum(lengths)
    part = [(cell, local) for cell, length in enumerate(lengths) for local in range(length)]
    sites = product(range(period), repeat=4)
    counts = {}
    owners = {}
    for site in sites:
        cells, coords = zip(*(part[x] for x in site))
        if 0 in coords:
            continue
        for axis in range(1, 4):
            if coords[axis] + 1 < lengths[cells[axis]]:
                owners[site, axis] = cells
                counts[cells] = counts.get(cells, 0) + 1
    for cell, count in counts.items():
        sides = [lengths[index] for index in cell]
        assert count == sum(prod(n - 1 - (i == axis) for i, n in enumerate(sides))
                            for axis in range(1, 4))
    def moved(site, axis):
        v = list(site)
        v[axis] = (v[axis]+1) % period
        return tuple(v)
    for site in product(range(period), repeat=4):
        for i, j in combinations(range(4), 2):
            edges = ((site, i), (site, j), (moved(site, i), j), (moved(site, j), i))
            assert len({owners[e] for e in edges if e in owners}) <= 1
    return len(owners)


def check_temporal_inverse(length):
    def green(r, s):
        return F(min(r, s)*(length-max(r, s)), length)
    for r in range(1, length):
        for s in range(1, length):
            assert 2*green(r,s)-green(r-1,s)-green(r+1,s) == (r == s)
    for r, s in product(range(length), repeat=2):
        assert (green(r+1,s+1)-green(r+1,s)-green(r,s+1)+green(r,s)
                == int(r == s)-F(1,length))
    assert sum(green(r,r) for r in range(length)) == F(length**2-1,6)


def dot(a, b):
    return sum(x*y for x, y in zip(a,b,strict=True))


def check_polarized_graph(slopes):
    # Rational points on each half-angle unit circle. Expand the two Clifford traces.
    sine = [2*t/(1+t*t) for t in slopes]
    cosine = [(1-t*t)/(1+t*t) for t in slopes]
    q = [2*s for s in sine]
    full_sine = [2*s*c for s,c in zip(sine,cosine)]
    w = dot(q,q)/2
    denom = w*w+dot(full_sine,full_sine)
    units = [[int(i == j) for i in range(4)] for j in range(4)]
    def graph(a,b):
        va, vb = ([u*c for u,c in zip(v,cosine)] for v in (a,b))
        sa, sb = dot(a,sine), dot(b,sine)
        exchange = w*(dot(va,vb)-sa*sb)-sb*dot(va,full_sine)-sa*dot(vb,full_sine)
        return F(dot(a,b),2)+exchange/denom
    assert denom >= 2*w
    assert sum(graph(e,e) for e in units)/dot(q,q) == 1/dot(q,q) + 2/denom
    for e in units:
        assert graph(e,q) == graph(q,e) == 0
        a = [v-dot(e,q)*h/dot(q,q) for v,h in zip(e,q)]
        assert graph(a,a) == dot(a,a)/2+w*sum((v*c)**2 for v,c in zip(a,cosine))/denom
        assert dot(a,a)/2 <= graph(a,a) <= dot(a,a)


if __name__ == '__main__':
    print('Selected edges in the 5+6 periodic tiling:', check_geometry((5,6)))
    for length in (5,6,7,18,36):
        check_temporal_inverse(length)
    assert F(18**2-1,3*18) * (1-F(3,18))**3 == F(40375,11664)
    for slopes in ((0,0,0,1), (0,1,1,1), (F(1,4),F(-2,5),F(3,7),F(-1,9))):
        check_polarized_graph(tuple(map(F,slopes)))
    length = 2**24
    delta = 3 - F(3*(length-2)*(length-1)**3,length**4)
    assert 0 < delta <= F(15,length)
    assert (F(26057112,10**7)-F(26005,10**4))**2 > F(22,7)**2*3*delta
    print('Dirichlet inverse, projected temporal covariance, Wilson traces and mass bound passed.')
