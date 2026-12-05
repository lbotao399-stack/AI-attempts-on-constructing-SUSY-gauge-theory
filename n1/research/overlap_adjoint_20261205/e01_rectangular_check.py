"""Exact Clifford, permutation-orbit and jet quotient ranks on the thermal torus."""
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
from runpy import run_path

import sympy as sp


def orbit(values, action):
    remaining = set(values)
    while remaining:
        item = min(remaining)
        equivalent = sorted({transform(item) for transform in action})
        remaining.difference_update(equivalent)
        yield equivalent


def main():
    spin_matrices = run_path(str(Path(__file__).with_name("verify_overlap.py")))["spin_matrices"]
    gamma, chir, spinj = spin_matrices()
    charge = spinj.inv() * chir
    directions = tuple(range(4))
    planes = list(combinations(directions, 2))
    derivatives = list(product(directions, planes))
    blades = [(j,) for j in directions] + planes
    basis = sp.eye(len(derivatives))
    cubic = {}
    for blade in blades:
        matrix = sp.prod(gamma[j] for j in blade)
        form = charge * matrix
        assert form.T == form
        cubic[blade] = sp.Matrix([
            form[i, j] * matrix[out, k] + form[i, k] * matrix[out, j] + form[j, k] * matrix[out, i]
            for out in directions for i, j, k in combinations_with_replacement(directions, 3)
        ])
    for sizes in [(2,3,4), (2,2,4), (2,2,2)]:
        perms = [p + (3,) for p in permutations(range(3)) if tuple(sizes[j] for j in p) == sizes]
        perm_sets = [lambda item, p=p: tuple(sorted(p[j] for j in item)) for p in perms]
        perm_pairs = [lambda item, p=p: (p[item[0]], tuple(sorted(p[j] for j in item[1]))) for p in perms]
        plane_orbits = list(orbit(planes, perm_sets))
        derivative_orbits = list(orbit(derivatives, perm_pairs))
        blade_orbits = list(orbit(blades, perm_sets))
        cubic_sums = [sum((cubic[item] for item in group), sp.zeros(80, 1)) for group in blade_orbits]
        cubic_mat = sp.Matrix.hstack(*cubic_sums)
        pivots = cubic_mat.rref()[1]
        dimension = len(derivative_orbits) + len(pivots)
        def jet(j, plane):
            return basis[:, derivatives.index((j, plane))]
        def invariant_relation(terms, cubics=()):
            a = sp.zeros(len(derivatives), 1)
            c = sp.zeros(80, 1)
            for p in perms:
                for sign, j, plane in terms:
                    a += sign * jet(p[j], tuple(sorted(p[k] for k in plane)))
                for sign, j in cubics:
                    c += sign * cubic[p[j],]
            return a.col_join(c)
        identities = []
        for triple in combinations(directions, 3):
            identities.append(invariant_relation([(1, j, tuple(k for k in triple if k != j)) for j in triple]))
        for plane in planes:
            identities.append(invariant_relation([(-1 if j in plane else 1, j, plane) for j in directions]))
        for k in directions:
            identities.append(invariant_relation([(1, j, tuple(sorted((j, k)))) for j in directions if j != k],
                                                 [(-1, k)]))
        relation_rank = sp.Matrix.hstack(*identities).rank()
        print(f"spatial {sizes}: planes {len(plane_orbits)}, derivative per position {len(derivative_orbits)}, "
              f"cubic {len(pivots)}, quotient {dimension-relation_rank}, pivots "
              f"{[blade_orbits[j] for j in pivots]}")
        expected = {
            (2, 3, 4): (6, 24, 5, 16),
            (2, 2, 4): (4, 14, 3, 8),
            (2, 2, 2): (2, 6, 1, 2),
        }
        assert (len(plane_orbits), len(derivative_orbits), len(pivots),
                dimension - relation_rank) == expected[sizes]


if __name__ == "__main__":
    main()
