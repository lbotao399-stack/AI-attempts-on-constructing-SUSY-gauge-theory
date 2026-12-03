"""Exact finite controls for the common-lattice and interpolation arguments."""

from fractions import Fraction
from itertools import product

A = ((1, 0, -2, 2), (0, 3, 0, 0), (2, 0, -1, -2), (2, 0, 2, 1))
AT = tuple(zip(*A))


def dot(x, y):
    return sum(i * j for i, j in zip(x, y))


def matvec(matrix, vector):
    return tuple(dot(row, vector) for row in matrix)


def axis_mask(z):
    return z[0] % 3 != 0 and all(i % 3 == 0 for i in z[1:])


def check_residues():
    residues = list(product(range(3), repeat=4))
    source = [v for v in residues if all(t % 3 == 0 for t in matvec(A, v))]
    target = [v for v in residues if all(t % 3 == 0 for t in matvec(AT, v))]
    assert len(source) == len(target) == 27
    assert source == [v for v in residues if (v[0] - 2*v[2] + 2*v[3]) % 3 == 0]
    assert target == [v for v in residues if (v[0] + 2*v[2] + 2*v[3]) % 3 == 0]
    assert sum(map(axis_mask, residues)) == 2
    assert all(not axis_mask(v) for v in source + target)
    for z in source:
        for level in range(8):
            rotated = tuple(v * 2**level // 3 for v in matvec(A, z))
            assert not axis_mask(rotated)
    rotated_axis = tuple(Fraction(v, 3) for v in AT[2])
    assert sum(v**4 for v in rotated_axis) == Fraction(11, 27)
    print("PASS: both index-three sublattices, density 2/81, angular value 11/27")


def check_dyadic_group():
    # Encode the 24 unit column choices at common denominator two.
    columns = [v for v in product(range(-2, 3), repeat=4) if dot(v, v) == 4]
    assert len(columns) == 24

    def frames(frame):
        if len(frame) == 4:
            return 1
        return sum(frames(frame + (v,)) for v in columns
                   if all(dot(v, w) == 0 for w in frame))

    assert frames(()) == 1152
    print("PASS: 24 normalized dyadic columns in 4D and 1152 orthogonal frames")


def check_local_interpolants():
    # Every chart polynomial is exact. Multiplying by a partition of unity
    # then preserves these polynomials for any smooth partition as in (1).
    x = Fraction(3, 7)
    for degree in range(9):
        for anchor in (-1, 0, 1):
            nodes = range(anchor, anchor + degree + 1)
            weights = []
            for j in nodes:
                value = Fraction(1)
                for k in nodes:
                    if j != k:
                        value *= (x - k) / (j - k)
                weights.append(value)
            for k in range(degree + 1):
                assert sum(w * j**k for w, j in zip(weights, nodes)) == x**k
    print("PASS: exact nodal reproduction through degree eight")


if __name__ == "__main__":
    check_residues()
    check_dyadic_group()
    check_local_interpolants()
