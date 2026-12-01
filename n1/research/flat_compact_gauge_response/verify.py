"""Exact probe calibration for the four-dimensional compact flat-response note."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product

AXES = range(4)
PLANES = tuple(combinations(AXES, 2))
ENTRIES = tuple(combinations_with_replacement(range(len(PLANES)), 2))
BASIS = tuple(tuple(int(i == j) for j in AXES) for i in AXES)
ZERO = (0, 0, 0, 0)
HALF = Fraction(1, 2)


def add(u, v):
    return tuple(a + b for a, b in zip(u, v))


def wedge(p, v):
    return tuple(p[i] * v[j] - p[j] * v[i] for i, j in PLANES)


def evaluation_row(q):
    return tuple((1 if i == j else 2) * q[i] * q[j] for i, j in ENTRIES)


def probes():
    result = [(BASIS[i], BASIS[j]) for i, j in PLANES]
    for a, b in combinations(range(6), 2):
        shared = set(PLANES[a]) & set(PLANES[b])
        if not shared:
            continue
        i, = shared
        v = [0] * 4
        for plane in (PLANES[a], PLANES[b]):
            j, = set(plane) - {i}
            v[j] = 1 if i < j else -1
        result.append((BASIS[i], tuple(v)))
    result.append((add(BASIS[0], BASIS[2]), add(BASIS[1], BASIS[3])))
    result.append((add(BASIS[0], BASIS[1]), add(BASIS[2], BASIS[3])))
    return result


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def exact_rank(matrix):
    work = [list(map(Fraction, row)) for row in matrix]
    pivot_row = 0
    for col in range(len(work[0])):
        pivot = next((i for i in range(pivot_row, len(work)) if work[i][col]), None)
        if pivot is None:
            continue
        work[pivot_row], work[pivot] = work[pivot], work[pivot_row]
        leading = work[pivot_row][col]
        work[pivot_row] = [value / leading for value in work[pivot_row]]
        for i in range(pivot_row + 1, len(work)):
            coefficient = work[i][col]
            if coefficient:
                work[i] = [v - coefficient * u
                           for v, u in zip(work[i], work[pivot_row])]
        pivot_row += 1
    return pivot_row


def reconstruct(observations, bivectors):
    t = {entry: Fraction(0) for entry in ENTRIES}
    for i in range(6):
        t[i, i] = observations[i]
    for y, q in zip(observations[6:18], bivectors[6:18]):
        a, b = [i for i in range(6) if q[i]]
        assert q[a] == q[b] == 1
        t[a, b] = HALF * (y - t[a, a] - t[b, b])
    # Both missing combinations are computed with the last three entries zero.
    tails = [HALF * (y - dot(evaluation_row(q), t.values()))
             for y, q in zip(observations[18:], bivectors[18:])]
    t[0, 5], t[1, 4] = tails
    assert t[2, 3] == 0
    return list(t.values())


def curvature_stencil(plane, v):
    """Four terms of the linearized positive plaquette on v."""
    i, j = plane
    return ((BASIS[i], v[j]), (ZERO, -v[j]), (BASIS[j], -v[i]), (ZERO, v[i]))


def lifts(x, y, lengths):
    choices = []
    for a, b, period in zip(x, y, lengths):
        positive = (b - a) % period
        negative = positive - period
        distance = min(positive, -negative)
        choices.append(tuple(r for r in (positive, negative) if abs(r) == distance))
    return tuple(product(*choices))


def stencil_row(lengths, p, v):
    """Compute the actual Fourier Hessian jet from pairs of plaquette edges."""
    stencils = [curvature_stencil(plane, v) for plane in PLANES]
    moment = {}
    for x in (ZERO,) + BASIS:
        for y in (ZERO,) + BASIS:
            choices = lifts(x, y, lengths)
            moment[x, y] = -HALF * sum(dot(p, r) ** 2 for r in choices) / len(choices)
    result = []
    for i, j in ENTRIES:
        entry = sum(a * b * moment[x, y] for x, a in stencils[i] for y, b in stencils[j])
        result.append(entry if i == j else 2 * entry)
    return result


def main():
    directions = probes()
    assert len(directions) == 20
    bivectors = [wedge(p, v) for p, v in directions]
    matrix = [evaluation_row(q) for q in bivectors]
    assert exact_rank(matrix) == 20
    kernel = tuple({(0, 5): 1, (1, 4): -1, (2, 3): 1}.get(pair, 0) for pair in ENTRIES)
    assert all(dot(row, kernel) == 0 for row in matrix)
    f_col = ENTRIES.index((2, 3))
    for column in range(21):
        tensor = [int(i == column) for i in range(21)]
        observations = [dot(row, tensor) for row in matrix]
        assert reconstruct(observations, bivectors) == [
            t - tensor[f_col] * n for t, n in zip(tensor, kernel)]
    for lengths in ((3, 3, 3, 3), (4, 5, 3, 7)):
        for (p, v), row in zip(directions, matrix):
            assert stencil_row(lengths, p, v) == list(row)
    print("20 probes, exact rank 20, one Pluecker null tensor")
    print("21 coefficient-basis reconstructions and 840 periodic stencil entries checked")


if __name__ == "__main__":
    main()
