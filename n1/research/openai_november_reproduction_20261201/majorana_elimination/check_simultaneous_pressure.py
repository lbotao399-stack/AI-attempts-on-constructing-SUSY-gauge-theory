"""Exact rooted plaquette products, clover orientations, and cutoff exponents."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

ORIGIN = (0, 0, 0, 0)
IDENTITY = (2, 0, 0, 0)  # Twice a unit Hurwitz quaternion.
UNITS = tuple(product((-1, 1), repeat=4)) + tuple(
    tuple(s if j == i else 0 for j in range(4)) for i in range(4) for s in (-2, 2)
)


def multiply(q, r):
    a, b, c, d = q
    w, x, y, z = r
    coordinates = (a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y,
                   a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w)
    assert all(v % 2 == 0 for v in coordinates)
    return tuple(v // 2 for v in coordinates)


def inverse(q):
    return (q[0], -q[1], -q[2], -q[3])


def shift(x, direction):
    y = list(x)
    y[abs(direction)-1] += 1 if direction > 0 else -1
    return tuple(y)


def path(word, start=ORIGIN):
    """Endpoint, ordered holonomy and linearized oriented edge chain."""
    x = start
    value = IDENTITY
    edges = Counter()
    for d in word:
        y = shift(x, d)
        base = x if d > 0 else y
        axis = abs(d)
        key = (base, axis)
        # Reproducible noncommuting link values on the four-dimensional cover.
        slot = (3*axis + sum((i+2)*(i+axis+2)*t for i, t in enumerate(base))
                + base[(axis-1) % 4]*base[axis % 4])
        q = UNITS[slot % len(UNITS)]
        value = multiply(value, q if d > 0 else inverse(q))
        edges[key] += 1 if d > 0 else -1
        x = y
    return x, value, edges


def coordinate_word(x):
    return [d for axis, t in enumerate(x, 1)
            for d in [axis if t >= 0 else -axis] * abs(t)]


def check_rooted_link(x, d):
    y = shift(x, d)
    word = coordinate_word(x) + [d]
    _, initial, initial_chain = path(word)
    factors = IDENTITY
    face_chain = Counter()
    i = len(word) - 1
    swaps = 0
    while i and abs(word[i-1]) > abs(d):
        prefix = word[:i-1]
        a = word[i-1]
        base, transport, _ = path(prefix)
        _, face, chain = path([a, d, -a, -d], base)
        factors = multiply(factors, multiply(multiply(transport, face), inverse(transport)))
        face_chain.update(chain)
        word[i-1:i+1] = [d, a]
        i -= 1
        swaps += 1
    assert swaps == sum(abs(t) for t in x[abs(d):])
    end, after, chain = path(coordinate_word(y))
    assert end == y and factors == multiply(initial, inverse(after))
    initial_chain.subtract(chain)
    assert initial_chain == face_chain
    return swaps


def check_clovers():
    leaves = {}
    for mu, nu in combinations(range(1, 5), 2):
        square = [mu, nu, -mu, -nu]
        family = []
        for start in range(4):
            cycle = square[start:] + square[:start]
            corner, _, _ = path(square[:start])
            base = tuple(-x for x in corner)
            _, transport, _ = path(square[:start], base)
            _, face, chain = path(square, base)
            end, rotated, rotated_chain = path(cycle)
            assert end == ORIGIN and rotated_chain == chain
            assert rotated == multiply(multiply(inverse(transport), face), transport)
            family.append(chain)
        leaves[(mu, nu)] = family
    # Compare the averaged curl and the sixteen leaf pairs on independent
    # unit-variance link directions, retaining contact terms of either sign.
    def pair(x, y):
        return sum(k*y[edge] for edge, k in x.items())
    counts = Counter()
    for left, right in product(leaves.values(), repeat=2):
        xs, ys = Counter(), Counter()
        for leaf in left:
            xs.update(leaf)
        for leaf in right:
            ys.update(leaf)
        entries = [pair(x, y) for x, y in product(left, right)]
        assert pair(xs, ys) == sum(entries)
        counts.update(entries)
    assert any(k < 0 for k in counts) and any(k > 0 for k in counts)
    return sum(counts.values())


def check_straight_strips():
    # Across adjacent segments the returning long sides cancel in this order.
    count = 0
    for a, b in product((-4, -3, -2, -1, 1, 2, 3, 4), repeat=2):
        if abs(a) == abs(b):
            continue
        for length, width in product((1, 2, 5, 7), (1, 2, 3)):
            boundary = [b]*length + [a] + [-b]*length + [-a]
            _, whole, whole_chain = path(boundary)
            joined = IDENTITY
            chain = Counter()
            for start in range(0, length, width):
                k = min(width, length-start)
                at, transport, _ = path([b]*start)
                _, segment, segment_chain = path([b]*k + [a] + [-b]*k + [-a], at)
                joined = multiply(multiply(multiply(transport, segment), inverse(transport)), joined)
                chain.update(segment_chain)
            assert whole == joined and whole_chain == chain
            count += 1
    # In these integer coordinates the 3d adjoint trace is 4*(Re q)^2 - 1.
    for q in UNITS:
        # Each column is the image of an imaginary quaternion under q(.)q^-1.
        basis = [tuple(2 if i == j else 0 for i in range(4)) for j in range(1, 4)]
        columns = [multiply(multiply(q, v), inverse(q)) for v in basis]
        trace = sum(Fraction(v[j], 2) for j, v in enumerate(columns, 1))
        assert trace == q[0]**2 - 1
        chord = sum((Fraction(v[i], 2)-int(i == j))**2
                    for j, v in enumerate(columns, 1) for i in range(1, 4))
        assert trace - 3 == -chord/2
    return count


def check_powers():
    for j in range(3):
        for base, power in ((Fraction(-1, 4), j+12),
                            (Fraction(-1, 2), j+14),
                            (Fraction(-1, 2), j+10)):
            assert base + Fraction(power, 60) <= Fraction(-1, 60)
        assert Fraction(j+6, 60) - 20 < -18
    assert -Fraction(1, 4) + Fraction(14, 60) == -Fraction(1, 60)
    strip = Fraction(1, 8)
    assert strip - Fraction(1, 3) < 0 and 3*strip - Fraction(1, 2) < 0
    assert Fraction(-1, 2) + 3*strip/2 < 0
    assert min(Fraction(1, 60)/2, strip) == Fraction(1, 120)


if __name__ == "__main__":
    points = list(product(range(-1, 2), repeat=4)) + [(2, -3, 1, -2), (-2, 1, -3, 2)]
    directions = (-4, -3, -2, -1, 1, 2, 3, 4)
    swaps = sum(check_rooted_link(x, d) for x, d in product(points, directions))
    pairs = check_clovers()
    strips = check_straight_strips()
    check_powers()
    print(len(points)*len(directions), "framed links,", swaps, "oriented plaquette swaps,",
          pairs, "clover leaf pairs,", strips, "ribbon decompositions;")
    print("24 exact adjoint trace cancellations, cutoff, mass integral and tail powers passed")
