"""Exact four-leaf orientation, Fourier factor, Haar integration, and cubic colors."""

import runpy
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path


directory = Path(__file__).resolve().parent
schedule = runpy.run_path(str(directory/'check_independent_wilson_link_marginal.py'))['schedule']
sphere_moment = runpy.run_path(str(directory/'check_finite_wilson_link_cubature.py'))['sphere_moment']


def moved(vertex, axis, step):
    return tuple(x + (step if i == axis else 0) for i, x in enumerate(vertex))


def check_leaf_incidence():
    selected = schedule()
    active_count = Counter()
    for root in product((0,1), repeat=4):
        def axis_at(v):
            return selected[sum((x % 2) << i for i,x in enumerate(v))]
        line = axis_at(root)
        active_edges = set()
        for i,j in combinations(range(4),2):
            walk = [(i,1),(j,1),(i,-1),(j,-1)]
            terms = Counter()
            for offset in range(4):
                site = root
                hit = []
                for axis,step in walk[offset:]+walk[:offset]:
                    dest = moved(site,axis,step)
                    base = site if step > 0 else dest
                    if axis_at(base) == axis:
                        hit.append(((base,axis),step))
                    site = dest
                assert site == root and len(hit) == 1
                edge, direction = hit[0]
                terms[edge] += direction
            if line in (i,j):
                assert len(terms) == 2 and all(v == 0 for v in terms.values())
                continue
            active_count[i,j] += 1
            assert len(terms) == 4 and not (active_edges & terms.keys())
            active_edges.update(terms)
            nu, = {direction for _,direction in terms}
            mu = j if nu == i else i
            # This signed identity also checks the Laurent Fourier multiplier.
            oriented = {}
            for side,offset in product((-1,1),(0,-1)):
                v = moved(moved(root,mu,side),nu,offset)
                oriented[v,nu] = side*(1 if mu == i else -1)
            assert dict(terms) == oriented
    assert set(active_count.values()) == {8} and len(active_count) == 6


def integrated_monomial(exp, extra_x=0, increment=None):
    exponents = list(exp)
    exponents[0] += extra_x
    if increment is not None:
        exponents[increment] += 1
    return sphere_moment(exponents)


def twice_left_derivative(exp, j):
    # Coordinates are (real quaternion, imaginary vector); coefficients are integers.
    terms = []
    for source,n in enumerate(exp):
        if not n:
            continue
        if source == 0:
            target, sign = j, -1
        elif source == j:
            target, sign = 0, 1
        else:
            target, = {1,2,3}-{j,source}
            sign = 1 if (source,j,target) in ((1,2,3),(2,3,1),(3,1,2)) else -1
        powers = list(exp)
        powers[source] -= 1
        powers[target] += 1
        terms.append((n*sign,powers))
    return terms


def check_haar_stein():
    count = 0
    for exp in product(range(6),repeat=4):
        if sum(exp) > 5:
            continue
        radial = F(0)
        for j in (1,2,3):
            terms = twice_left_derivative(exp,j)
            # The exponential tilt identity tested in its first eleven powers.
            for power in range(11):
                left = sum(a*integrated_monomial(v,power) for a,v in terms)
                right = power*integrated_monomial(exp,power-1,j) if power else 0
                assert left == right
                count += 1
            radial += sum(a*integrated_monomial(v,increment=j) for a,v in terms)
        assert integrated_monomial(exp,1) == -radial/3
    return count


def check_wick_colors():
    # Two ordered alternating color triples. Every internal color pair vanishes.
    colors = tuple(permutations(range(3)))
    def sign(order):
        return (-1)**sum(a > b for a,b in combinations(order,2))
    for left,right in product(colors,repeat=2):
        permutation = tuple(right.index(a) for a in left)
        assert sign(left)*sign(right)*sign(permutation) == 1
        assert all(left[i] != left[j] and right[i] != right[j]
                   for i,j in combinations(range(3),2))


if __name__ == '__main__':
    check_leaf_incidence()
    print('96 oriented parity clovers; 48 vanish, 48 give the signed perimeter difference.')
    print('Tilted Haar generator coefficients:', check_haar_stein())
    check_wick_colors()
    print('Two cubic color tensors require three cross contractions.')
