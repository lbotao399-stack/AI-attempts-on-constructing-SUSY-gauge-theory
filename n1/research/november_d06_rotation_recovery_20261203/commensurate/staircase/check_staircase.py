"""Finite mod-two geometry and the numeric inequalities used in staircase.md."""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from math import factorial


def advance(point, direction, length=1):
    result = list(point)
    result[direction] += length
    return tuple(result)


def ribbon(anchor, steps, height=3):
    """The flat rectangle is the special case of a straight spatial path."""
    cells = set()
    position = anchor
    for direction, sign in steps:
        end = advance(position, direction, sign)
        lower = min(position, end)
        for time in range(height):
            cells.add((advance(lower, 0, time), 0, direction))
        position = end
    return cells


def edge_boundary(cells):
    edge_counts = Counter()
    for vertex, first, second in cells:
        edge_counts.update(((vertex, first), (vertex, second),
                            (advance(vertex, first), second),
                            (advance(vertex, second), first)))
    return {edge for edge, count in edge_counts.items() if count % 2}


def projected_sizes(cells):
    projections = [Counter() for _ in range(4)]
    for vertex, first, second in cells:
        assert first == 0
        projections[second][vertex[0], vertex[second]] += 1
    return [sum(count % 2 for count in plane.values()) for plane in projections[1:]]


def haar_factor(cells, disks):
    edges = set()
    vertices = set()
    for cell in cells:
        for vertex, direction in edge_boundary({cell}):
            vertices.update((vertex, advance(vertex, direction)))
            edges.add((vertex, direction))
    return Q(2)**(len(vertices) - len(edges) - len(cells) - disks)


def check_tracefree_rows():
    spatial = [[1, -8, -4], [-8, 1, -4], [4, 4, -7]]
    for i in range(3):
        for j in range(3):
            assert sum(spatial[k][i]*spatial[k][j] for k in range(3)) == 81*(i == j)
    crosses = [spatial[(k+1) % 3][0]*spatial[(k+2) % 3][1]
               - spatial[(k+2) % 3][0]*spatial[(k+1) % 3][1] for k in range(3)]
    assert crosses == [9*spatial[k][2] for k in range(3)]
    first_row, second_row = [1, 0, -1], [1, -2, 1]
    assert first_row[::-1] == [-x for x in first_row] and second_row[::-1] == second_row
    assert sum(first_row) == sum(second_row) == 0
    terms = Counter()
    for i, first_weight in enumerate(first_row):
        for j, second_weight in enumerate(second_row):
            for first_sign in [-1, 1]:
                for second_sign in [-1, 1]:
                    first = [(k+1, first_sign*(1 if spatial[k][i] > 0 else -1))
                             for k in range(3) for _ in range(abs(spatial[k][i]))]
                    second = [(k+1, second_sign*(1 if spatial[k][j] > 0 else -1))
                              for k in range(3) for _ in range(abs(spatial[k][j]))]
                    cells = ribbon((0, 0, 0, 0), first, 9)
                    cells |= ribbon((1000, 10, -4, 1), second, 9)
                    area = 9*(len(first)+len(second))
                    assert len(cells) == sum(projected_sizes(cells)) == area
                    assert haar_factor(cells, 2) == Q(1, 4**area)
                    terms[area] += Q(first_weight*second_weight, 4)
    assert terms == {234: -1, 252: 2, 270: -1}
    coefficient = Q(1, 4**234)
    link_bound = 8*601**4
    rank_bound, face_bound = 24*link_bound, 6*link_bound
    mass_bound = 4 + 128*rank_bound/coefficient
    beta_bound = min(Q(1, 2*face_bound),
                     coefficient*factorial(235)/(512*face_bound**235))
    assert 4*rank_bound/(mass_bound-4) == coefficient/32
    assert 16*face_bound**235*beta_bound/factorial(235) <= coefficient/32
    print("Trace-free spatial rows, projected areas 234, 252, 270, signed "
          "coefficient -4^(-234) and error constants passed.")


def check():
    numerator = [
        [3, 0, 0, 0],
        [0, -1, 2, 2],
        [0, 2, -1, 2],
        [0, 2, 2, -1],
    ]
    for i in range(4):
        for j in range(4):
            assert sum(numerator[k][i]*numerator[k][j] for k in range(4)) == 9*(i == j)
            assert numerator[i][j] % 2 == (i == j)

    anchors = [(2, 3, 5, 7), (102, 1, 3, -4)]
    axial = [(1, 1)]*3
    aligned = set().union(*(ribbon(a, axial) for a in anchors))
    assert projected_sizes(aligned) == [18, 0, 0]
    assert len(edge_boundary(aligned)) == 24
    assert len(aligned) == 18
    coefficient = haar_factor(aligned, 2)
    assert coefficient == Q(1, 4**18)

    tilted_steps = [(1, -1), (2, 1), (2, 1), (3, 1), (3, 1)]
    orders = set(permutations(tilted_steps))
    assert len(orders) == 30
    for steps in orders:
        tilted = set().union(*(ribbon(a, steps) for a in anchors))
        assert projected_sizes(tilted) == [6, 12, 12]
        assert len(edge_boundary(tilted)) == 32
        assert len(tilted) == 30

    link_bound = 8*81**4
    face_bound = 6*link_bound
    rank_bound = 24*link_bound
    mass_bound = 4 + 16*rank_bound/coefficient
    beta_bound = min(Q(1, 2*face_bound),
                     coefficient*factorial(19)/(64*face_bound**19))
    assert 4*rank_bound/(mass_bound-4) == coefficient/4
    assert beta_bound*face_bound <= Q(1, 2)
    assert 2*face_bound**19*beta_bound/factorial(19) <= coefficient/32
    assert (coefficient/2 - coefficient/32)/2 - coefficient/16 >= coefficient/8
    coarse_cells = {(anchor, 0, 1) for anchor in anchors}
    coarse_coefficient = haar_factor(coarse_cells, 2)
    assert coarse_coefficient == Q(1, 16)
    beta_coarse = min(Q(1, 2*face_bound),
                      coarse_coefficient*factorial(3)/(64*face_bound**3))
    assert 2*face_bound**3*beta_coarse/factorial(3) <= coarse_coefficient/32
    assert coarse_coefficient/8 == Q(1, 128)
    print(f"Triadic numerator, 30 tilted paths, projected areas 18 and 30, "
          f"aligned Haar coefficient {coefficient}, coarse coefficient "
          f"{coarse_coefficient}, and constants passed.")


if __name__ == "__main__":
    check()
    check_tracefree_rows()
