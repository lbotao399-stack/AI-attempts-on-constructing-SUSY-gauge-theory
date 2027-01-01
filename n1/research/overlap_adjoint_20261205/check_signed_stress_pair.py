"""Exact two-stress scalar contact calculation for proper signed axes in 4D.

With the sign of the second momentum absorbed, the maps are
    (D U)_{j;kl} = sum_i p_i U_{ij;kl},
    (C b)_{jl}   = sum_k p_k (b_{j;kl} - b_{l;kj}).
U is symmetric in each pair and under pair exchange (even polynomial).
The second divergence is determined by exchange. The test checks im D = ker C
in each allowed degree. It does not measure the physical Ward coefficients.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations

AXES = range(4)
PAIRS = tuple(combinations_with_replacement(AXES, 2))
SLOTS = {
    "U": [a + b for a, b in combinations_with_replacement(PAIRS, 2)],
    "b": [(i,) + pair for i in AXES for pair in PAIRS],
    "C": list(combinations(AXES, 2)),
}


def canonical(kind, indices):
    """Return canonical tensor indices and the sign from reordering."""
    if kind == "U":
        a, b = sorted((sorted(indices[:2]), sorted(indices[2:])))
        return tuple(a + b), 1
    if kind == "b":
        return (indices[0], *sorted(indices[1:])), 1
    return tuple(sorted(indices)), 1 if indices[0] < indices[1] else -1


def basis(kind, degree):
    """Signed orbit sums on tensor indices and ordinary monomial indices."""
    seen = set()
    vectors = []
    for slots in SLOTS[kind]:
        for powers in combinations_with_replacement(AXES, degree):
            if (slots, powers) in seen:
                continue
            # Even flips force all four multiplicities to have the same parity.
            parity = {(slots + powers).count(i) % 2 for i in AXES}
            if len(parity) != 1:
                continue
            odd = parity.pop()
            orbit = {}
            consistent = True
            for perm in permutations(AXES):
                inversions = sum(perm[i] > perm[j] for i, j in combinations(AXES, 2))
                # A proper lift of perm has product of axis signs = sign(perm).
                indices, sign = canonical(kind, tuple(perm[i] for i in slots))
                key = indices, tuple(sorted(perm[i] for i in powers))
                value = sign * (-1) ** (odd * inversions)
                if orbit.setdefault(key, value) != value:
                    consistent = False  # a stabilizer forces this orbit to zero
            seen.update(orbit)
            if consistent:
                vectors.append(orbit)
    return vectors


def matrix(source, target, kind):
    """Read one coefficient per disjoint target orbit, including its sign."""
    rows = []
    for orbit in target:
        ((j, *rest), powers), sign = next(iter(orbit.items()))
        row = [0] * len(source)
        # Multiplication by p_i removes one i from the requested monomial,
        # with no multiplicity even when several of the indices are equal.
        for i in set(powers):
            smaller = list(powers)
            smaller.remove(i)
            if kind == "U":
                terms = [(1, (i, j, *rest))]
            else:
                (k,) = rest
                terms = [(1, (j, i, k)), (-1, (k, i, j))]
            for factor, indices in terms:
                slots, _ = canonical(kind, indices)
                for col, vector in enumerate(source):
                    row[col] += sign * factor * vector.get((slots, tuple(smaller)), 0)
        rows.append(row)
    return rows


def rank(matrix_rows):
    pivots = {}
    for values in matrix_rows:
        row = list(map(Fraction, values))
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in pivots:
                pivots[i] = [x / row[i] for x in row]
                break
            row = [x - row[i] * y for x, y in zip(row, pivots[i])]
    return len(pivots)


def check_cubic(tensors, data, divergence, compatibility):
    """Test b_{j;kk} = p_j (p_j² + p_k²), which distinguishes k at fixed j."""
    def coefficients(orbits, formula):
        return [formula(*next(iter(orbit))) for orbit in orbits]

    def tensor(slots, powers):
        i, j, k, l = slots
        return int(i == j and k == l) * ((powers == (i, i)) + (powers == (k, k)))

    def first(slots, powers):
        j, k, l = slots
        return int(k == l) * ((powers == (j, j, j)) + (powers == tuple(sorted((j, k, k)))))

    u = coefficients(tensors, tensor)
    b = coefficients(data, first)
    assert [sum(x * y for x, y in zip(row, u)) for row in divergence] == b
    assert first((0, 1, 1), (0, 1, 1)) != first((0, 2, 2), (0, 1, 1))
    # Dropping p_j p_k² preserves signed axes but breaks double divergence.
    bad = coefficients(data, lambda s, m: int(s[1] == s[2] and m == (s[0],) * 3))
    assert any(sum(x * y for x, y in zip(row, bad)) for row in compatibility)


def check(degree, expected):
    tensors = basis("U", degree - 1)
    data = basis("b", degree)
    constraints = basis("C", degree + 1)
    divergence = matrix(tensors, data, "U")
    compatibility = matrix(data, constraints, "b")
    for row in compatibility:
        for column in zip(*divergence):
            assert sum(x * y for x, y in zip(row, column)) == 0
    ranks = rank(divergence), rank(compatibility)
    assert sum(ranks) == len(data)
    dimensions = len(tensors), len(data), len(constraints)
    assert dimensions + ranks == expected
    if degree == 3:
        check_cubic(tensors, data, divergence, compatibility)
    print(f"d={degree}  dimensions={dimensions}  ranks={ranks}  im D = ker C")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check(1, (3, 3, 0, 3, 0))
    check(3, (9, 10, 2, 8, 2))
    check(5, (28, 26, 4, 22, 4))
