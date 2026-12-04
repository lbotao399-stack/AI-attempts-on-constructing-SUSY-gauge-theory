"""Check the link incidences and sharp interior dimensions of the clover rank tests."""
from collections import Counter
from itertools import combinations, product
from math import comb
from fractions import Fraction

from sympy import Matrix, eye


def leaves(site, period):
    def edge_path(path):
        current = list(site)
        edges = []
        for direction, sign in path:
            if sign < 0:
                current[direction] = (current[direction] - 1) % period
            edges.append((tuple(current), direction))
            if sign > 0:
                current[direction] = (current[direction] + 1) % period
        assert tuple(current) == site
        return edges

    result = {}
    for i, j in combinations(range(4), 2):
        steps = ((i, 1), (j, 1), (i, -1), (j, -1))
        result[i, j] = [edge_path(steps[k:] + steps[:k]) for k in range(4)]
    return result


def support(period):
    x = (period - 1,) * 4
    faces = leaves(x, period)
    incidence = Counter(edge for plane in faces.values() for leaf in plane for edge in leaf)
    for (i, j), plane in faces.items():
        base = list(x)
        base[i] = (base[i] + 1) % period
        private = (tuple(base), j)
        assert private == plane[0][1] and incidence[private] == 1
    # Centers farther apart than three on an axis have disjoint vertex supports.
    for offsets in product((-3, 0, 3), repeat=3):
        if any(offsets):
            y = (x[0],) + tuple((x[i]+offsets[i-1]) % period for i in range(1,4))
            other = leaves(y, period)
            assert all(edge not in incidence for plane in other.values()
                       for leaf in plane for edge in leaf)
    assert sum(incidence.values()) == 96


def rank_one_dimension(rows, cols):
    # Tangent to factorized rank-one matrices at the first coordinate pair.
    left = eye(rows)[:, 0]
    right = eye(cols)[:, 0]
    differentials = []
    for index in range(rows):
        differentials.append(eye(rows)[:, index] * right.T)
    for index in range(cols):
        differentials.append(left * eye(cols)[:, index].T)
    tangent = Matrix.hstack(*(v.reshape(rows*cols, 1) for v in differentials))
    return rows*cols - tangent.rank()


def rectangle_budget():
    for n in range(36, 300, 3):
        for length in (1, 2, 3, 4):
            copies = 2*(n//(2*length))
            extent = copies*length
            assert extent <= n < extent+2*length
            assert (extent*n**3)*n == (length*n**4)*copies
            for offset in range(length+1):
                marked = {(block*length + (offset if block%2 == 0 else length-offset)) % extent
                          for block in range(copies)}
                assert len(marked) == (copies if 0 < offset < length else copies//2)


def site_mass_budget():
    # Exercise the exterior-power order away from a common eigenbasis.
    base = Matrix([[3, 1, 0], [1, 3, 1], [0, 1, 3]])
    shift = Matrix.diag(-1, 0, 1) / 36
    assert base*shift != shift*base
    for degree in range(1, 4):
        slots = list(combinations(range(3), degree))
        def exterior(matrix):
            return Matrix([[matrix.extract(rows, cols).det() for cols in slots]
                           for rows in slots])
        shifted = exterior(base + shift)
        assert (shifted - exterior(base-eye(3)/36)).is_positive_semidefinite
        assert (exterior(base+eye(3)/36) - shifted).is_positive_semidefinite
    # Each site has six scalar insertions per history. The complex vacuum
    # bound uses exp(t) <= 1/(1-t), valid for 0 <= t < 1.
    vacuum_cost = Fraction(6, 32) / (1 - Fraction(1, 2592))
    assert 1/(1-vacuum_cost) < Fraction(5, 4)
    for log_cost, order in ((7, 189), (3, 81)):
        assert Fraction(log_cost, order) == Fraction(1, 27)
    assert Fraction(4*(-4)+1, 2*27) == -Fraction(15, 54)


def union_bound():
    # The half-of-roots bound works for either parity of the class size.
    for n in range(1, 25):
        assert sum(comb(n,k)*2**(4*(n-k)) for k in range((n+1)//2, n+1)) <= 2**(3*n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for period in (36, 39, 48):
        support(period)
    assert rank_one_dimension(9, 2) == 8
    assert rank_one_dimension(3, 6) == 10
    union_bound()
    rectangle_budget()
    site_mass_budget()
    print("Private edges, disjoint supports, codimensions, union bounds and reflected block counts passed; site-mass orders and rates passed.")
