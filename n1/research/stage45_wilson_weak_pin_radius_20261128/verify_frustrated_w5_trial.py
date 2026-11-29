"""Exact finite verification of the fully frustrated W5 scalar trial."""

from fractions import Fraction
from itertools import product

DIMENSION = 4
COARSE_PARITIES = list(product(range(2), repeat=DIMENSION))
ONE = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
MINUS_ONE = tuple(-coefficient for coefficient in ONE)


def translate(vertex, direction):
    return tuple(value ^ (axis == direction) for axis, value in enumerate(vertex))


def antipode(vertex):
    return tuple(value ^ 1 for value in vertex)


def sign(vertex, direction):
    return (-1) ** sum(vertex[:direction])


def dot(a, b):
    return sum(left * right for left, right in zip(a, b))


def conjugate(q):
    return q[0], -q[1], -q[2], -q[3]


def quaternion_product(q, r):
    a, b, c, d = q
    e, f, g, h = r
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def product_quaternions(*values):
    result = ONE
    for value in values:
        result = quaternion_product(result, value)
    return result


def gauge_potentials():
    even = [vertex for vertex in COARSE_PARITIES if sum(vertex) % 2 == 0]
    classes = sorted({min(vertex, antipode(vertex)) for vertex in even})
    assert len(classes) == 4
    basis = {
        label: tuple(Fraction(i == j) for i in range(4))
        for j, label in enumerate(classes)
    }
    potential = {
        vertex: basis[min(vertex, antipode(vertex))]
        for vertex in even
    }
    for vertex in COARSE_PARITIES:
        if sum(vertex) % 2 == 0:
            continue
        neighbors = [translate(vertex, axis) for axis in range(DIMENSION)]
        assert len({min(neighbor, antipode(neighbor)) for neighbor in neighbors}) == 4
        potential[vertex] = tuple(
            sum(
                Fraction(sign(vertex, axis), 2) * potential[neighbor][component]
                for axis, neighbor in enumerate(neighbors)
            )
            for component in range(DIMENSION)
        )
    assert all(dot(q, q) == 1 for q in potential.values())
    return potential


def plaquette(link, vertex, first, second):
    return product_quaternions(
        link(vertex, first),
        link(translate(vertex, first), second),
        conjugate(link(translate(vertex, second), first)),
        conjugate(link(vertex, second)),
    )


def main():
    potential = gauge_potentials()

    def center_link(vertex, direction):
        return tuple(sign(vertex, direction) * a for a in ONE)

    def pure_gauge_link(vertex, direction):
        return quaternion_product(
            potential[vertex], conjugate(potential[translate(vertex, direction)])
        )

    reference = Fraction(0)
    pin = Fraction(0)
    for vertex in COARSE_PARITIES:
        for direction in range(DIMENSION):
            center = center_link(vertex, direction)
            average = pure_gauge_link(vertex, direction)
            assert dot(average, average) == 1
            assert dot(center, average) == Fraction(1, 2)
            pin += 4 * (1 - dot(center, average))
        for first in range(DIMENSION):
            for second in range(first + 1, DIMENSION):
                coarse_face = plaquette(center_link, vertex, first, second)
                trial_face = plaquette(pure_gauge_link, vertex, first, second)
                assert coarse_face == MINUS_ONE
                assert trial_face == ONE
                assert coarse_face == conjugate(coarse_face)
                reference += 2 * (1 - coarse_face[0]) ** 2

    cells = len(COARSE_PARITIES)
    assert reference == 48 * cells
    assert pin == 8 * cells
    assert (reference - pin) / cells == 40
    print("PASS 96 frustrated center faces, 64 flat signed overlaps = 1/2, gap/cell = 40")


if __name__ == "__main__":
    main()
