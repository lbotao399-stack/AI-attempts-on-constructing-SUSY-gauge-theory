"""Exact Wilson path identities and thermal flux-folding congruences for issue 305."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations


# A monomial is a reduced Clifford mask and a reduced word in four unitary shifts.
IDENTITY = {(0, ()): Fraction(1)}


def shift(direction):
    return {(0, (direction,)): Fraction(1)}


def gamma(direction):
    return {(1 << (direction - 1), ()): Fraction(1)}


def scaled(coefficient, polynomial):
    return {word: coefficient * value for word, value in polynomial.items()}


def add(*polynomials):
    result = defaultdict(Fraction)
    for polynomial in polynomials:
        for word, value in polynomial.items():
            result[word] += value
    return {word: value for word, value in result.items() if value}


def difference(first, second):
    return add(first, scaled(-1, second))


def multiply(first, second):
    result = defaultdict(Fraction)
    for (left_mask, left_path), left_value in first.items():
        for (right_mask, right_path), right_value in second.items():
            inversions = sum(
                (left_mask >> (index + 1)).bit_count()
                for index in range(4) if right_mask & (1 << index)
            )
            path = list(left_path)
            for step in right_path:
                if path and path[-1] == -step:
                    path.pop()
                else:
                    path.append(step)
            result[left_mask ^ right_mask, tuple(path)] += (
                (-1) ** inversions * left_value * right_value
            )
    return {word: value for word, value in result.items() if value}


def adjoint(polynomial):
    result = {}
    for (mask, path), value in polynomial.items():
        degree = mask.bit_count()
        reverse = tuple(-step for step in reversed(path))
        result[mask, reverse] = (-1) ** (degree * (degree - 1) // 2) * value
    return result


def commutator(first, second):
    return difference(multiply(first, second), multiply(second, first))


def lap(direction):
    return difference(IDENTITY, scaled(Fraction(1, 2), add(shift(direction), shift(-direction))))


def diff(direction):
    return scaled(Fraction(1, 2), difference(shift(direction), shift(-direction)))


def inc(direction):
    return add(lap(direction), multiply(gamma(direction), diff(direction)))


def check_wilson_pairs():
    for i in range(1, 5):
        assert multiply(adjoint(inc(i)), inc(i)) == add(inc(i), adjoint(inc(i)))
    for i, j in combinations(range(1, 5), 2):
        step = difference(IDENTITY, shift(i))
        positive = multiply(multiply(adjoint(step), lap(j)), step)
        cross = add(multiply(adjoint(inc(i)), inc(j)), multiply(adjoint(inc(j)), inc(i)))
        first = scaled(Fraction(1, 2), multiply(adjoint(step), commutator(step, lap(j))))
        remainder = add(
            first, adjoint(first),
            multiply(gamma(j), commutator(lap(i), diff(j))),
            multiply(gamma(i), commutator(lap(j), diff(i))),
            scaled(-1, multiply(multiply(gamma(i), gamma(j)), commutator(diff(i), diff(j)))),
        )
        assert difference(cross, positive) == remainder
        assert max(len(path) for _, path in remainder) <= 3


def check_fold(cell, copies):
    period = cell * copies
    modulus = cell ** 2

    def tree_gauge(space, time):
        return -(time // cell) * cell * space

    def tiled(space, time):
        seam = -cell * (space % cell) if time % cell == cell - 1 else 0
        return time % cell, seam

    def reference(space, time):
        return time, -period * space if time == period - 1 else 0

    def folded(space, time):
        return min(time, period - time), 0

    def face(links, space, time):
        spatial, temporal = links(space, time)
        return (spatial + links((space + 1) % period, time)[1]
                - links(space, (time + 1) % period)[0] - temporal) % modulus

    for time in range(period):
        for space in range(period):
            spatial, temporal = tiled(space, time)
            ref_space, ref_time = reference(space, time)
            gauge = tree_gauge(space, time)
            assert (gauge + spatial - tree_gauge((space + 1) % period, time) - ref_space) % modulus == 0
            assert (gauge + temporal - tree_gauge(space, (time + 1) % period) - ref_time) % modulus == 0
            assert face(reference, space, time) == modulus - 1
            assert face(folded, space, time) == (modulus - 1 if time < period // 2 else 1)
            if time < period // 2:
                assert reference(space, time) == folded(space, time)
    return period ** 2


if __name__ == "__main__":
    check_wilson_pairs()
    faces = sum(check_fold(cell, copies) for cell, copies in ((4, 3), (8, 3), (32, 3), (8, 9)))
    print("4 single-direction and 6 mixed Wilson identities verified coefficientwise.")
    print(f"{faces} tiled-to-reference gauge transformations and folded 34 plaquettes verified.")
