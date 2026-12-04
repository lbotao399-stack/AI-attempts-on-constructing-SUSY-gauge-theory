"""Check the link incidences and sharp interior dimensions of the clover rank tests."""
from collections import Counter
from itertools import combinations, product
from math import comb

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
    print("Private edges, disjoint supports, codimensions 8 and 10, and finite union bounds passed.")
