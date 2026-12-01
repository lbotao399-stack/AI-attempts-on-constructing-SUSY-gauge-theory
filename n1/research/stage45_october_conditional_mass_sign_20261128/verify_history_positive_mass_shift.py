"""Exact oriented plaquette and adjoint Casimir replay for the mass shift."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

DIMENSION = 4
SIDE = 9
DEPTH = 2
SCALE = 3**DEPTH
COLOR = (1, 2, 3)
AXES = tuple(tuple(int(a == b) for a in range(3)) for b in range(3))


def shift(x, axis, direction=1):
    return tuple((coord + (direction if axis == b else 0)) % SIDE
                 for b, coord in enumerate(x))


def cross(x, y):
    return tuple(x[(a+1) % 3]*y[(a+2) % 3] - x[(a+2) % 3]*y[(a+1) % 3]
                 for a in range(3))


def square(x):
    return sum(value*value for value in x)


def vertex_test(x):
    return tuple(sum((axis+1)*(a+3)*(z+a)**2 for axis,z in enumerate(x)) % 17 - 8
                 for a in range(3))


def link_test(x, direction):
    return tuple(sum((axis+2)*(direction+a+1)*(z+a)**3
                     for axis,z in enumerate(x)) % 13 - 6
                 for a in range(3))


def forest_edge(x):
    """Step toward the centered root of the first level cell."""
    for axis, pos in enumerate(x):
        rest = pos % 3
        if rest == 0:
            return x, axis
        if rest == 2:
            return shift(x, axis, -1), axis
    return None


def main():
    vertices = tuple(product(range(SIDE), repeat=DIMENSION))
    forest = set(filter(None, (forest_edge(x) for x in vertices)))
    assert len(forest) == (SIDE // 3)**4 * (3**4 - 1)
    casimir = sum(square(cross(axis, COLOR)) for axis in AXES)
    assert casimir == 2*square(COLOR)

    displacement = {x: vertex_test(x) for x in vertices}
    angles = {}
    linear_link = {}
    for x, direction in product(vertices, range(DIMENSION)):
        edge = x, direction
        y = shift(x, direction)
        angles[edge] = (0, 0, 0) if edge in forest else link_test(x, direction)
        rotation = cross(angles[edge], COLOR)
        # This is SCALE^2 times the fine covariant-gradient variation.
        linear_link[edge] = tuple(SCALE**2 * (r-l)+rot for l,r,rot in
                                  zip(displacement[x],displacement[y],rotation))

    incidence = Counter()
    plaquette_sum = 0
    free_occurrences = 0
    for x in vertices:
        for a,b in combinations(range(DIMENSION),2):
            positive = (x,a), (shift(x,a),b)
            negative = (shift(x,b),a), (x,b)
            edges = positive+negative
            incidence.update(edges)
            count = sum(edge not in forest for edge in edges)
            assert count > 0
            free_occurrences += count
            curl = tuple(angles[positive[0]][j]+angles[positive[1]][j]
                         -angles[negative[0]][j]-angles[negative[1]][j]
                         for j in range(3))
            rotated = cross(curl, COLOR)
            residual = tuple(linear_link[positive[0]][j]+linear_link[positive[1]][j]
                             -linear_link[negative[0]][j]-linear_link[negative[1]][j]
                             for j in range(3))
            assert residual == rotated
            bound = 4 * sum(square(linear_link[edge]) for edge in edges)
            assert square(residual) <= bound
            plaquette_sum += square(residual)
    assert set(incidence) == set(linear_link) and set(incidence.values()) == {6}
    assert plaquette_sum <= 24 * sum(map(square,linear_link.values()))

    # For the rational covariance K=I/5 on all free coordinates, sum
    # expectations of the exact lower quadratic form from the proof.
    n_faces = 6*len(vertices)
    lower = Fraction(free_occurrences*casimir, 48*SCALE**4*5)
    required = Fraction((SIDE//SCALE)**4*square(COLOR), 4*5)
    assert lower >= required > 0
    print(f"{n_faces} oriented plaquettes, incidence 6, {free_occurrences} free occurrences")
    print(f"exact toy Gaussian energy lower bound {lower} >= {required}")


if __name__ == "__main__":
    main()
