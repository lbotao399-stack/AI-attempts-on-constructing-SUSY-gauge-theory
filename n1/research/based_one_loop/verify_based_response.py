"""Exact S4 orbit and transverse Ward tests for the original native action."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product


AXES = range(4)
GROUP = tuple(permutations(AXES))


def exterior_character(permutation, degree):
    """Return trace on exterior powers of the four real coordinate directions."""
    from itertools import combinations

    trace = 0
    for axes in combinations(AXES, degree):
        image = [permutation[axis] for axis in axes]
        if sorted(image) == list(axes):
            inversions = sum(x > y for i, x in enumerate(image) for y in image[i + 1 :])
            trace += (-1) ** inversions
    return trace


def rank(rows):
    """Row rank by exact elimination."""
    basis = {}
    for row in rows:
        row = list(map(Fraction, row))
        for pivot in sorted(basis):
            scale = row[pivot]
            if scale:
                row = [a - scale * b for a, b in zip(row, basis[pivot])]
        pivot = next((i for i, entry in enumerate(row) if entry), None)
        if pivot is not None:
            basis[pivot] = [entry / row[pivot] for entry in row]
    return len(basis)


def orbit_key(degree, mu, nu, powers):
    candidates = []
    for permutation in GROUP:
        left, right = permutation[mu], permutation[nu]
        image = tuple(sorted(permutation[i] for i in powers))
        candidates.append(((left, right, image), 1))
        candidates.append(((right, left, image), (-1) ** degree))
    key = min(term for term, _ in candidates)
    signs = {sign for term, sign in candidates if term == key}
    return key, signs.pop() if len(signs) == 1 else 0


def polarization_dimensions(degree):
    # H_{mu nu}(p) = H_{nu mu}(-p), followed by p_mu H_{mu nu}=0.
    monomials = tuple(combinations_with_replacement(AXES, degree))
    ward = {}
    slots = set()
    for mu, nu in product(AXES, repeat=2):
        for powers in monomials:
            slot, sign = orbit_key(degree, mu, nu, powers)
            if sign:
                slots.add(slot)
                equation = nu, tuple(sorted((mu, *powers)))
                ward.setdefault(equation, Counter())[slot] += sign
    slots = sorted(slots)
    return len(slots) - rank([row[slot] for slot in slots] for row in ward.values())


def curvature_data(momentum, polarization, diagonal):
    curvature = [[p * v - q * u for q, v in zip(momentum, polarization)]
                 for p, u in zip(momentum, polarization)]
    squared = sum(curvature[i][j] ** 2 for j in AXES for i in range(j))
    contraction = [sum(diagonal[i] * curvature[i][j] for i in AXES) for j in AXES]
    return squared, sum(entry * entry for entry in contraction)


def main():
    exterior_traces = [[exterior_character(p, k) for p in GROUP] for k in range(5)]
    invariants = [sum(character) // len(GROUP) for character in exterior_traces]
    assert invariants == [1, 1, 0, 0, 0]
    vector = exterior_traces[1]
    kinetic = [sum(a * b for a, b in zip(vector, character)) // len(GROUP)
               for character in exterior_traces]
    assert kinetic == [1, 2, 1, 0, 0]
    transverse = [polarization_dimensions(k) for k in range(3)]
    assert transverse == [0, 0, 2]
    diagonal = (1, 1, 1, 1)
    momentum = (1, -1, 0, 0)
    transverse_plane = (0, 0, 1, -1)
    planes = [curvature_data(momentum, u, diagonal) for u in (diagonal, transverse_plane)]
    assert planes == [(8, 32), (4, 0)]
    print("Fixed exterior forms in degrees 0 through 4:", invariants)
    print("Equivariant maps from the vector to exterior degrees 0 through 4:", kinetic)
    print("Transverse two-point coefficients in momentum degrees 0 through 2:", transverse)
    print("Two angular probes (curvature norm squared, contracted norm squared):", planes)


if __name__ == "__main__":
    main()
