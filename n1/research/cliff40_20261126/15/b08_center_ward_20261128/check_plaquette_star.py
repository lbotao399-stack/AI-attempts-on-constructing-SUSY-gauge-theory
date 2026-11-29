"""Exact chord-volume, face-incidence and mass-window checks for a four-dimensional star."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial


def chord_volume(x, integral=False):
    # Inclusion-exclusion for 23 independent uniform coordinates on [0,1].
    n = 23
    power = n + int(integral)
    return sum((-1)**k * comb(n, k) * max(x - k, 0)**power for k in range(n+1)) / factorial(power)


def step(vertex, axis, direction):
    result = list(vertex)
    result[axis] += direction
    return tuple(result)


def star(origin):
    faces = []
    for i, j in combinations(range(4), 2):
        for v, w in product((-1, 1), repeat=2):
            first = step(origin, i, v)
            last = step(origin, j, w)
            opposite = step(first, j, w)
            sides = [(origin, first), (first, opposite), (opposite, last), (last, origin)]
            faces.append([tuple(sorted(edge)) for edge in sides])
    return faces


def main():
    origin = (0,) * 4
    faces = star(origin)
    occurrences = Counter(edge for face in faces for edge in face)
    assert len(faces) == 24
    for face in faces:
        private = [edge for edge in face if origin not in edge and occurrences[edge] == 1]
        assert len(private) == 2
        assert any(edge[0][3] == edge[1][3] for edge in private)
    for axis in range(4):
        bond = tuple(sorted((origin, step(origin, axis, 1))))
        assert sum(face.count(bond) for center in product(range(-1, 3), repeat=4)
                   for face in star(center)) == 24

    x = Fraction(91, 10)
    assert 0 < 24 * chord_volume(x) < 1
    mean = 2*x - 48*chord_volume(x, integral=True)
    assert Fraction(171068, 10000) < mean < Fraction(171069, 10000)
    assert mean/(192*72) > Fraction(1, 809)
    assert mean/(192*Fraction(2628, 41)) > Fraction(1, 720)
    print('24 faces, spatial private edges, 24 incidences and both exact mass thresholds passed.')


if __name__ == '__main__':
    main()
