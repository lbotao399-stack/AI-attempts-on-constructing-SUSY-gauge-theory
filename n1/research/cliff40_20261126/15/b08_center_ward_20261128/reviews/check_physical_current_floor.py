"""Exact checks for the spatial torus integrations and powers in physical_current_floor.md."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import factorial


def shifted(point, direction, period):
    result = list(point)
    result[direction] = (result[direction] + 1) % period
    return tuple(result)


def plaquette_edges(point, first, second, period):
    return (
        (point, first),
        (shifted(point, first, period), second),
        (shifted(point, second, period), first),
        (point, second),
    )


def check_peeling(period):
    faces_by_edge = defaultdict(set)
    edges_by_face = {}
    selected = []

    def add(point, first, second):
        face = (point, first, second)
        assert face not in edges_by_face
        edges = plaquette_edges(point, first, second, period)
        for edge in edges:
            faces_by_edge[edge].add(face)
        edges_by_face[face] = edges

    for x, y, z in product(range(period), repeat=3):
        if x < period - 1:
            add((x, y, z), 0, 1)
            add((x, y, z), 0, 2)
        elif y < period - 1:
            add((x, y, z), 0, 1)
        if x == period - 1 and y == 0 and z < period - 1:
            add((x, y, z), 0, 2)
        if x == 0 and (y < period - 1 or z < period - 1):
            add((x, y, z), 1, 2)

    for z in range(period):
        for y in range(period - 1, 0, -1):
            selected.append(((period - 1, y, z), 0))
    for z in range(period - 1, 0, -1):
        selected.append(((period - 1, 0, z), 0))

    for x in range(period - 1, 0, -1):
        for y, z in product(range(period), repeat=2):
            for direction in (1, 2):
                selected.append(((x, y, z), direction))

    for z in range(period - 1, 0, -1):
        selected.append(((0, period - 1, z), 1))
    for y in range(period - 1, 0, -1):
        for z in range(period):
            selected.append(((0, y, z), 2))

    assert len(selected) == len(edges_by_face) == 2 * period**3 - 2
    for edge in selected:
        remaining = faces_by_edge[edge]
        assert len(remaining) == 1, (period, edge, remaining)
        face = next(iter(remaining))
        for member in edges_by_face.pop(face):
            faces_by_edge[member].remove(face)
    assert not edges_by_face


def check_exponents():
    for n in (3, 4, 6, 12, 36, 48, 96):
        v = n**3
        assert 3 * (8 * v + 1) - 6 * v - 3 * (2 * v - 2) == 12 * v + 9
        assert v - 1 + 3 * v + (2 * v - 2) + 3 * v == 9 * v - 3
        assert 3 * v * (n - 1) + v - 1 + 2 * v - 2 == 3 * n * v - 3
        assert (12 * v + 12) * (n - 3) - (9 * v - 3) * (n - 4) - (3 * n * v - 3) == 15 * (n - 3)
    assert 9 + Fraction(8, 3) < 12
    e_lower = sum(Fraction(1, factorial(k)) for k in range(9))
    assert 1536 < e_lower**8
    assert 2**108 * 10**4 < e_lower**85
    assert 2**22 * 2**6 < e_lower**20


if __name__ == "__main__":
    for size in (3, 4, 5, 6, 8, 12, 36):
        check_peeling(size)
    check_exponents()
    print("Exact torus plaquette elimination, scalar constants, and four exponents passed.")
