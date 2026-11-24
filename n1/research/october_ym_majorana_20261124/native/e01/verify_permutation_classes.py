"""Independent orbit and quotient ranks for the original native E01 classification."""

from fractions import Fraction
from itertools import combinations, permutations, product


axes = range(4)
group = tuple(permutations(axes))


def oriented_image(permutation, exterior):
    image = tuple(permutation[i] for i in exterior)
    inversions = sum(left > right for left, right in combinations(image, 2))
    return tuple(sorted(image)), (-1) ** inversions


def count_orbits(derivative, source_degree, target_degree):
    source = tuple(combinations(axes, source_degree))
    target = tuple(combinations(axes, target_degree))
    indices = set(product(axes if derivative else (None,), source, target))
    channels = 0
    while indices:
        d, left, right = next(iter(indices))
        orbit = {}
        consistent = True
        for permutation in group:
            left_p, left_sign = oriented_image(permutation, left)
            right_p, right_sign = oriented_image(permutation, right)
            new = (None if d is None else permutation[d], left_p, right_p)
            sign = left_sign * right_sign
            if orbit.setdefault(new, sign) != sign:
                consistent = False
        indices.difference_update(orbit)
        channels += int(consistent)
    return channels


def rank(rows):
    echelon = {}
    for row in rows:
        row = list(map(Fraction, row))
        for pivot, basis_row in sorted(echelon.items()):
            coefficient = row[pivot]
            row = [a - coefficient * b for a, b in zip(row, basis_row)]
        for pivot, value in enumerate(row):
            if value:
                echelon[pivot] = [coefficient / value for coefficient in row]
                break
    return len(echelon)


def main():
    relevant = [count_orbits(False, 2, grade) for grade in (1, 3)]
    derivative = [count_orbits(True, 2, grade) for grade in (1, 3)]
    mass = [count_orbits(False, 2, grade) for grade in (0, 2, 4)]
    bianchi = [count_orbits(False, 3, grade) for grade in (1, 3)]
    gauge = [count_orbits(False, 1, grade) for grade in (1, 3)]
    assert (relevant, derivative, mass, bianchi, gauge) == (
        [1, 1], [4, 4], [0, 2, 0], [0, 2], [2, 0]
    )

    # A4 rotation classes (identity, 3-cycle, double transposition).
    proper_even = ((1, 2), (8, 1), (3, 0))
    cubic_pure = sum(size * x * (x**3 - 2 * x) for size, x in proper_even)
    cubic_mixed = sum(size * x**2 * (x**2 - 1) for size, x in proper_even)
    assert (cubic_pure, cubic_mixed) == (0, 12)

    # Columns give the six O(3) covariants a through f and the cubic J_n.
    identities = [
        [0, 1, 0, 1, 0, 0, 0],  # Bianchi, one parallel index
        [0, 0, 0, 0, 0, 1, 0],  # Bianchi, purely transverse
        [0, 0, 1, 0, 0, 0, -1],  # parallel gauge equation
        [1, 0, 0, 0, 1, 0, 1],  # transverse gauge equation
        [-1, 0, -1, 1, 0, 0, 0],  # electric curvature times Dirac equation
        [0, 1, 0, 0, -1, 1, 0],  # transverse curvature times Dirac equation
    ]
    assert rank(identities) == 5
    assert rank(identities + [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0]]) == 7
    print('S4 odd-output derivative placements 4+4, relevant 1+1, mass descendants 2')
    print('Bianchi 2, gauge 2, axial cubic multiplicity 0+1, combined derivative/EOM rank 5')
    print('Massless dimension 9/2 quotient dimension 8 + 1 - 5 = 4')


if __name__ == '__main__':
    main()
