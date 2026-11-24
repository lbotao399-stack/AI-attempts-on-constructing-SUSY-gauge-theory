"""Exact free-word, incidence and constant checks for physical_history_coercivity.md."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


AXES = range(4)
ZERO = (0,) * 4


def move(x, axis, length):
    return tuple(t + (length if k == axis else 0) for k, t in enumerate(x))


def edge_word(start, steps):
    x = start
    word = []
    for axis, sign in steps:
        y = move(x, axis, sign)
        word.append(((x if sign == 1 else y, axis), sign))
        x = y
    return word, x


def inverse(word):
    return [(edge, -sign) for edge, sign in reversed(word)]


def reduce_word(word):
    reduced = []
    for edge, sign in word:
        if reduced and reduced[-1] == (edge, -sign):
            reduced.pop()
        else:
            reduced.append((edge, sign))
    return reduced


def square_edges(n, mu, nu):
    directions = [(mu, 1), (nu, 1), (mu, -1), (nu, -1)]
    return [edge for edge in directions for _ in range(n)]


def connector(root, offset):
    return edge_word(root, [(axis, 1) for axis, length in enumerate(offset)
                            for _ in range(length)])


def check_lifted_words(n):
    for mu, nu in combinations(AXES, 2):
        coarse, endpoint = edge_word(ZERO, square_edges(n, mu, nu))
        assert endpoint == ZERO
        for r in product(range(3), repeat=4):
            full = []
            for (base, axis), sign in coarse:
                root = tuple(3 * x for x in base)
                before, line_start = connector(root, r)
                straight, line_end = edge_word(line_start, [(axis, 1)] * 3)
                after, after_end = connector(move(root, axis, 3), r)
                assert line_end == after_end
                path = before + straight + inverse(after)
                full += path if sign > 0 else inverse(path)
            before, start = connector(ZERO, r)
            fine_square, end = edge_word(start, square_edges(3 * n, mu, nu))
            assert start == end
            assert reduce_word(full) == reduce_word(before + fine_square + inverse(before))


def check_incidence(n):
    offsets = tuple(product(range(n), repeat=4))
    boundary = Counter()
    filling = Counter()
    for mu, nu in combinations(AXES, 2):
        oriented = square_edges(n, mu, nu)
        assert len(oriented) == 4 * n
        for r in offsets:
            contour, _ = edge_word(r, oriented)
            for (base, axis), sign in contour:
                key = tuple(s % n for s in base), axis
                boundary[key] += 1
            for u, v in product(range(n), repeat=2):
                base = move(move(r, mu, u), nu, v)
                filling[tuple(s % n for s in base), mu, nu] += 1
    assert len(boundary) == 4 * n**4 and set(boundary.values()) == {6 * n}
    assert len(filling) == 6 * n**4 and set(filling.values()) == {n**2}
    digits = {3 * a + b for a in range(n) for b in range(3)}
    assert digits == set(range(3 * n))


def check_double_telescoping(length):
    # The binary word records precisely which factors are deviations P-M.
    # Every term of degree >=2 occurs once according to its last two deviations.
    terms = Counter()
    for second in range(length):
        for first in range(second):
            for prefix in product((0, 1), repeat=first):
                word = prefix + (1,) + (0,) * (second - first - 1)
                word += (1,) + (0,) * (length - second - 1)
                terms[word] += 1
    expected = {w for w in product((0, 1), repeat=length) if sum(w) >= 2}
    assert set(terms) == expected
    assert all(c == 1 for c in terms.values())


def main():
    for n in (1, 3):
        check_lifted_words(n)
        check_incidence(n)
    for length in range(1, 12):
        check_double_telescoping(length)
    assert 1 + 24 * Fraction(9, 8) == 28
    assert 84 * Fraction(9, 8) == Fraction(189, 2)
    d_squared = Fraction(189**2, 2)
    assert 16 * 28 == 448
    for j in range(1, 15):
        for i in range(j + 1):
            n = 3**(j - i)
            radius = 12 * (n - 1)
            assert (2 * (radius + 2)) // n + 1 <= 27
            assert 3 * (radius + 2) + 6 <= 12 * (3 * n - 1)
            assert n == 1 or 2 * n <= 12 * (n - 1)
    print('PASS full 81-offset noncommuting lifts, oriented and tiled incidence,')
    print('double telescoping, exact constants and backwards-box geometry')
    print('C =', 27**4 * 48 * 448 * d_squared)


if __name__ == '__main__':
    main()
