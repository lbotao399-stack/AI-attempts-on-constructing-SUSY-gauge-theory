"""Finite checks for the ternary commensurate Wilson–Majorana comparison."""

from fractions import Fraction
from itertools import permutations, product

import sympy as sp


def clifford_and_rotation():
    sigma = (sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1))
    zero = sp.zeros(2)
    gamma = [sp.diag(1, 1, -1, -1)]
    for direction in sigma:
        gamma.append(zero.row_join(sp.I * direction).col_join(
            (-sp.I * direction).row_join(zero)))
    identity = sp.eye(4)
    action = sp.Matrix([[1, 2, 2], [2, 1, -2], [-2, 2, -1]]) / 3
    lift = (identity + gamma[3] * gamma[2] + gamma[1] * gamma[3]) / sp.sqrt(3)
    assert action.T * action == sp.eye(3) and action.det() == 1
    assert 3 * action[:, 0] == sp.Matrix([1, 2, -2])
    assert (lift.H * lift).applyfunc(sp.simplify) == identity
    assert sp.simplify(lift.det()) == 1
    assert (lift * gamma[0] * lift.H).applyfunc(sp.simplify) == gamma[0]
    for col in range(3):
        image = sum((action[row, col] * gamma[row + 1] for row in range(3)),
                    sp.zeros(4))
        assert (lift * gamma[col + 1] * lift.H - image).applyfunc(sp.simplify) == sp.zeros(4)
    chirality = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    chiral = (identity + chirality) / 2
    minus = (identity - gamma[1]) / 2
    assert chiral * minus * chiral == chiral / 2
    return minus, identity - minus


def test_cut_counts():
    # For a degree-three crossing free of singleton edges the occupancies
    # can only be 3 on one edge. Four labels already cover every partition.
    surviving = [v for v in product(range(4), repeat=4)
                 if sum(v) == 3 and 1 not in v]
    assert all(sorted(v) == [0, 0, 0, 3] for v in surviving)
    assert len(surviving) == 4
    for degree in range(1, 12, 2):
        valid = any(1 not in v and sum(v) == degree
                    for v in product(range(degree + 1), repeat=3))
        assert valid == (degree >= 3)


def chain_test(length, minus, plus):
    # Nontrivial integrable gauge links on a unique axial path. The integer
    # signed rotations are adjoint SU(2) transports. Check full site-spin-color
    # hopping; no simulation or sample mean is used.
    colors = [sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]]),
              sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]])]
    size = 12 * (length + 1)
    chain = sp.MutableSparseMatrix.zeros(size)
    path = sp.eye(3)
    for i in range(length):
        color = colors[i % len(colors)]
        path = path * color
        left = slice(12 * i, 12 * (i + 1))
        right = slice(12 * (i + 1), 12 * (i + 2))
        chain[left, right] = sp.kronecker_product(minus, color)
        chain[right, left] = sp.kronecker_product(plus, color.T)
    power = sp.SparseMatrix.eye(size)
    target = slice(-12, None)
    for n in range(length + 2):
        first_last = power[:12, target]
        if n == length:
            assert first_last == sp.kronecker_product(minus, path)
        else:
            assert first_last == sp.zeros(12)
        if n > 0:
            assert power[:12, :12] == sp.zeros(12)
        if n == length + 1:
            assert power == sp.zeros(size)
        power = power * chain
    assert (path / 2).det() == sp.Rational(1, 8)


def planar_haar_moments():
    # The 24 proper signed permutations reproduce the first and third adjoint
    # Haar moments here. The analytical proof uses Haar invariance on SU(2).
    rotations = []
    for perm in permutations(range(3)):
        for signs in product((-1, 1), repeat=3):
            matrix = sp.zeros(3)
            for i in range(3):
                matrix[i, perm[i]] = signs[i]
            if matrix.det() == 1:
                rotations.append(matrix)
    assert len(rotations) == 24
    assert sum(rotations, sp.zeros(3)) == sp.zeros(3)
    for rows in product(range(3), repeat=3):
        for cols in product(range(3), repeat=3):
            moment = sum(mat[rows[0], cols[0]] * mat[rows[1], cols[1]]
                         * mat[rows[2], cols[2]] for mat in rotations) / 24
            expected = sp.LeviCivita(*rows) * sp.LeviCivita(*cols) / 6
            assert moment == expected


def fixed_support_comparison():
    # The inverse image under R of each grid point in the rotated bump
    # determines membership. Strict inequalities match the nonzero supports.
    for k in (1, 3, 9, 27):
        radius = (k + 4) // 5
        axis = []
        rotated = []
        for u in product(range(-radius, radius + 1), repeat=4):
            if all(10 * abs(i) < k for i in u):
                axis.append(u)
            t, x, y, z = u
            pre = (3 * t, x + 2 * y - 2 * z,
                   2 * x + y + 2 * z, 2 * x - 2 * y - z)
            if all(10 * abs(i) < 3 * k for i in pre):
                rotated.append(u)
        radius_ax = (k - 1) // 10
        axis_min = 3 * k - 2 * radius_ax
        tilted_center = (0, k, 2 * k, -2 * k)
        tilted_min = min(
            sum(abs(v[i] + tilted_center[i] - u[i]) for i in range(4))
            for v in rotated for u in rotated)
        inward_pairs = 0
        for u in axis:
            for v in axis:
                diff = (v[0]-u[0], 3*k+v[1]-u[1], v[2]-u[2], v[3]-u[3])
                dist = sum(map(abs, diff))
                assert dist >= axis_min
                if dist == axis_min:
                    assert diff == (0, axis_min, 0, 0)
                    inward_pairs += 1
        assert inward_pairs == (2 * radius_ax + 1) ** 3
        assert tilted_min >= Fraction(21, 5) * k > axis_min
        print(f"k={k:2d}  axial min={axis_min:3d}  rotated min={tilted_min:3d}"
              f"  inward pairs={inward_pairs}")


def private_link_in_tilted_plaquette():
    def path(start, word):
        vertices = [start]
        for axis in word:
            point = list(vertices[-1])
            point[abs(axis) - 1] += 1 if axis > 0 else -1
            vertices.append(tuple(point))
        return vertices

    zero = (0, 0, 0)
    p = (1, 2, 2, -3, -3)
    q = (1, 1, 2, 3, 3)
    first = path(zero, p)
    second = path(first[-1], q)
    fourth = path(zero, q)[::-1]
    third = path(fourth[0], p)[::-1]
    assert first[-1] == (1, 2, -2)
    assert fourth[0] == (2, 1, 2)
    assert second[-1] == third[0] and third[-1] == fourth[0]
    loop = first + second[1:] + third[1:] + fourth[1:]
    private = frozenset(((1, 1, 0), (1, 2, 0)))
    assert sum(frozenset(pair) == private for pair in zip(loop, loop[1:])) == 1
    assert all(vertex[0] % 3 for vertex in private)


if __name__ == "__main__":
    minus, plus = clifford_and_rotation()
    test_cut_counts()
    planar_haar_moments()
    for length in (1, 3, 5):
        chain_test(length, minus, plus)
    fixed_support_comparison()
    private_link_in_tilted_plaquette()
    print("Exact spin, color, chain, occupancy, support and private-link checks passed.")
