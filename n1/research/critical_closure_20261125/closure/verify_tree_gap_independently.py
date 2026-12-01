#!/usr/bin/env python3
"""Independent exact restriction certificate for the root agent's tree gap.

This uses a dense basis of the zero-mean subspace. It does not use the
root proof's leaf-elimination recurrence, pivot table, or certificate.
SymPy exact rationals are required. No floating-point eigensolver is used.
"""

from itertools import product
import sympy as sp


def verify():
    sites = list(product(range(3), repeat=4))
    index = {site: i for i, site in enumerate(sites)}
    shifted = sp.zeros(81)
    for site in sites[1:]:
        parent = list(site)
        parent[max(axis for axis in range(4) if site[axis])] -= 1
        i, j = index[site], index[tuple(parent)]
        shifted[i, i] += 54
        shifted[j, j] += 54
        shifted[i, j] -= 54
        shifted[j, i] -= 54
    shifted -= sp.eye(81)
    assert shifted * sp.ones(81, 1) == -sp.ones(81, 1)

    # Every column is e_i-e_0. These 80 independent columns span precisely
    # the orthogonal complement of the constant vector.
    basis = sp.zeros(81, 80)
    for i in range(80):
        basis[i + 1, i] = 1
        basis[0, i] = -1
    assert sp.ones(1, 81) * basis == sp.zeros(1, 80)
    restricted = basis.T * shifted * basis
    triangular, diagonal = restricted.LDLdecomposition(hermitian=False)
    assert all(diagonal[i, i] > 0 for i in range(80))
    assert triangular * diagonal * triangular.T == restricted
    print("PASS independent dense rational LDL: all 80 zero-mean pivots positive;")
    print("all 6400 reconstruction entries verified; tree-plus-average gap > 1/108.")


if __name__ == "__main__":
    verify()
