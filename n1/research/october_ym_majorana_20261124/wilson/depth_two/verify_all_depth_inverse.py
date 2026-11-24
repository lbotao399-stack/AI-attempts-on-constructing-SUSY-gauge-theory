"""Exact color-order, terminal-leaf and exponent checks for recursive inverse moments."""

from fractions import Fraction
from itertools import permutations, product


def compose(left, right):
    return tuple((1 if axis > 0 else -1) * left[abs(axis) - 1]
                 for axis in right)


def transpose(rotation):
    result = [0] * 3
    for column, axis in enumerate(rotation, 1):
        result[abs(axis) - 1] = column if axis > 0 else -column
    return tuple(result)


def matrix(rotation):
    return tuple(tuple((1 if axis > 0 else -1) * (abs(axis) == row + 1)
                       for axis in rotation) for row in range(3))


def multiply(left, right):
    return tuple(tuple(sum(left[i][k]*right[k][j] for k in range(3))
                       for j in range(3)) for i in range(3))


def total(entries):
    result = [[0]*3 for _ in range(3)]
    for entry in entries:
        for i, row in enumerate(entry):
            for j, value in enumerate(row):
                result[i][j] += value
    return tuple(tuple(row) for row in result)


def main():
    rotations = []
    for perm in permutations((1, 2, 3)):
        parity = (-1)**sum(perm[i] > perm[j] for i in range(3)
                           for j in range(i+1, 3))
        for a, b, c in product((-1, 1), repeat=3):
            if a*b*c*parity == 1:
                rotations.append(tuple(i*j for i, j in zip(perm, (a, b, c))))
    assert len(rotations) == 24
    identity = (1, 2, 3)
    assert all(compose(r, transpose(r)) == identity for r in rotations)

    def pair(parent, child):
        return (rotations[(11*parent + 7*child + 2) % 24],
                rotations[(5*parent + 13*child + 1) % 24])

    # The level-one row applied to its identical fine embedding is I. At
    # depth three the nontrivial color average has 81² equally weighted terms.
    direct = []
    recursive = []
    for y in range(81):
        actual, fine = pair(100, y)
        children = []
        for z in range(81):
            lower_actual, lower_fine = pair(y, z)
            direct.append(matrix(compose(compose(actual, lower_actual),
                                         transpose(compose(fine, lower_fine)))))
            children.append(matrix(compose(lower_actual, transpose(lower_fine))))
        recursive.append(multiply(multiply(matrix(actual), total(children)),
                                  matrix(transpose(fine))))
    assert total(direct) == total(recursive)
    assert total(direct) != ((0, 0, 0),)*3

    # Each such terminal entering edge belongs to exactly one root path.
    edges = {}
    for offset in product(range(3), repeat=4):
        pos = [0]*4
        for axis, count in enumerate(offset):
            for _ in range(count):
                edge = (tuple(pos), axis)
                edges[edge] = edges.get(edge, 0) + 1
                pos[axis] += 1
    assert len(edges) == 80
    assert all(edges[((a, b, c, 1), 3)] == 1
               for a, b, c in product(range(3), repeat=3))

    internal = 0
    for depth in range(2, 10):
        internal = 1 + 3*internal
        assert 2*internal == 3**(depth-1) - 1
        sharp = Fraction(1, 12*internal-4)
        assert 2*sharp*(6*internal-3) + 2*sharp == 1
        if depth == 2:
            assert sharp == Fraction(1, 8)
    print("PASS: 6,561 ordered rotation products versus recursive color "
          "matrices, 27 terminal leaves, and 8 exact moment thresholds.")


if __name__ == "__main__":
    main()
