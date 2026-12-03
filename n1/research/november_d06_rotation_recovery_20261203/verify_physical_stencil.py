"""Exact finite arithmetic for the signed-source stencil and angular test bounds."""

from fractions import Fraction
from itertools import product
from math import comb

import numpy as np


def check_derivative_weights():
    for order in range(1, 13):
        for degree in range(2 * order + 1):
            moment = sum(
                Fraction((-1) ** (j + 1) * comb(2 * order, order - j),
                         j * comb(2 * order, order))
                * (j**degree - (-j)**degree)
                for j in range(1, order + 1)
            )
            assert moment == int(degree == 1)
    shell = [x for x in product(range(-1, 2), repeat=4)
             if sum(t * t for t in x) == 1]
    assert sum(x[0]**4 - Fraction(3*x[0] + 4*x[1], 5)**4
               for x in shell) == Fraction(576, 625)
    equal_axis = Fraction(1, 2)
    finite_contact = (3 * 4 * equal_axis**12 + 4 * equal_axis**14) / 4
    assert 1 - finite_contact == Fraction(16371, 16384)
    rank_ratio = Fraction(comb(4, 3), comb(6, 3))
    assert 2 * rank_ratio * (1 - Fraction(2, 2**6)) == Fraction(31, 80)
    print("Centered derivatives q=1..12, center sum 576/625, contact losses "
          "16371/16384 and 31/80 verified.")


# All array operations below are exact in the chosen finite field. Even the
# largest raw dot product is bounded by 972*(p-1)^2 < 2^63 before reduction.
PRIME = 65537
SIDE = 3
SITES = list(product(range(SIDE), repeat=4))
EYE3 = np.eye(3, dtype=np.int64)
EYE4 = np.eye(4, dtype=np.int64)


def clifford():
    imaginary = 256
    assert imaginary**2 % PRIME == PRIME - 1
    pauli = (
        np.array([[0, 1], [1, 0]]),
        np.array([[0, -imaginary], [imaginary, 0]]),
        np.diag([1, -1]),
    )
    zero = np.zeros((2, 2), dtype=np.int64)
    axes = [np.diag([1, 1, -1, -1])]
    for sigma in pauli:
        axes.append(np.block([[zero, imaginary * sigma],
                              [-imaginary * sigma, zero]]) % PRIME)
    charge = (axes[0] @ axes[2]) % PRIME
    assert not np.any((charge + charge.T) % PRIME)
    for i, gi in enumerate(axes):
        assert not np.any((charge @ gi + gi.T @ charge) % PRIME)
        for j, gj in enumerate(axes):
            assert not np.any((gi @ gj + gj @ gi - 2*(i == j)*EYE4) % PRIME)
    return axes, charge


def color_link(site, axis):
    # Unit quaternions (3 +/- 4 e_j)/5, with varying axes on all links.
    j = (axis + site[axis] + site[(axis + 3) % 4]) % 3
    vec = np.zeros(3, dtype=np.int64)
    vec[j] = 4 * (-1) ** (site[(axis + 1) % 4] + axis)
    x, y, z = vec
    cross = np.array([[0, -z, y], [z, 0, -x], [-y, x, 0]])
    return ((-7*EYE3 + 2*np.outer(vec, vec) + 6*cross)
            * pow(25, -1, PRIME)) % PRIME


def block(site):
    index = SITES.index(site)
    return slice(12*index, 12*(index + 1))


def wilson():
    axes, charge = clifford()
    dimension = 12 * len(SITES)
    matrix = 7 * np.eye(dimension, dtype=np.int64)  # m=3
    links = {}
    for site in SITES:
        for axis in range(4):
            next_site = list(site)
            next_site[axis] = (site[axis] + 1) % SIDE
            target = tuple(next_site)
            seam = -1 if axis == 0 and target[0] == 0 else 1
            adjoint = color_link(site, axis)
            assert not np.any((adjoint.T @ adjoint - EYE3) % PRIME)
            links[site, axis] = adjoint
            for origin, dest, sign, color in [(site, target, -1, adjoint),
                                              (target, site, 1, adjoint.T)]:
                hop = -seam * (EYE4 + sign*axes[axis]) * pow(2, -1, PRIME)
                matrix[block(origin), block(dest)] += np.kron(hop % PRIME, color)
    origin = SITES[0]
    one, two = links[origin, 0], links[origin, 1]
    assert np.any((one @ two - two @ one) % PRIME)
    ex, ey = (1, 0, 0, 0), (0, 1, 0, 0)
    plaquette = one @ links[ex, 1] % PRIME @ links[ey, 0].T % PRIME @ two.T % PRIME
    assert np.any((plaquette - EYE3) % PRIME)
    return matrix % PRIME, np.kron(np.eye(len(SITES), dtype=np.int64),
                                    np.kron(charge, EYE3))


def solve_mod(matrix, rhs):
    # Partial columns of the full inverse, with an explicit nonzero pivot
    # check in every column. Factor and solve without floating point.
    n = len(matrix)
    aug = np.concatenate([matrix, rhs], axis=1).copy()
    for i in range(n):
        hits = np.flatnonzero(aug[i:, i])
        if not len(hits):
            raise ValueError(f"singular physical specialization at pivot {i}")
        pivot = i + hits[0]
        if pivot != i:
            aug[[i, pivot]] = aug[[pivot, i]]
        row = aug[i, i:] * pow(int(aug[i, i]), -1, PRIME) % PRIME
        aug[i, i:] = row
        aug[i+1:, i:] = (aug[i+1:, i:] - aug[i+1:, i, None] * row) % PRIME
    solution = aug[:, n:].copy()
    for i in reversed(range(n-1)):
        solution[i] = (solution[i] - aug[i, i+1:n] @ solution[i+1:]) % PRIME
    return solution


def check_wilson():
    matrix, charge = wilson()
    # Charge is on-site. Assemble its product without a dense 972^3 multiply.
    local_charge = charge[:12, :12]
    kinetic = (local_charge @ matrix.reshape(-1, 12, len(matrix))).reshape(matrix.shape) % PRIME
    assert not np.any((kinetic + kinetic.T) % PRIME)
    anchor = block(SITES[0])
    cols = np.flatnonzero(np.any(matrix[anchor, :], axis=0))
    rhs = np.eye(len(matrix), dtype=np.int64)[:, cols]
    propagator = solve_mod(kinetic, rhs)
    assert not np.any((kinetic @ propagator - rhs) % PRIME)
    bare_eom_pair = matrix @ propagator % PRIME @ matrix[anchor, cols].T % PRIME
    contracted = bare_eom_pair @ local_charge % PRIME
    assert np.array_equal(contracted, matrix[:, anchor])
    support = np.flatnonzero(np.any(contracted.reshape(len(SITES), 12, 12), axis=(1, 2)))
    assert len(support) == 9
    print(f"Actual {SIDE}^4 AP/P Wilson matrix over F_{PRIME}: "
          f"{len(matrix)} pivots, {len(cols)} inverse columns, "
          f"all {contracted.size} double-EOM entries verified; {len(support)} supported sites.")


if __name__ == "__main__":
    check_derivative_weights()
    check_wilson()
