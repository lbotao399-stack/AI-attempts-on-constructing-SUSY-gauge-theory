"""Exact checks for the two-scale plaquette estimate in four dimensions."""

from fractions import Fraction
from collections import Counter
from itertools import combinations, product


# Quarter-turn rotations and one reflection generate eight integer O(2) matrices.
IDENTITY = (1, 0, 0, 1)
MINUS_IDENTITY = (-1, 0, 0, -1)


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h


def transpose(matrix):
    a, b, c, d = matrix
    return a, c, b, d


def norm_squared_of_sum(left, right):
    return sum((a + b) ** 2 for a, b in zip(left, right))


def inverse_word(word):
    return [-letter for letter in reversed(word)]


def conjugate_word(prefix, word):
    return prefix + word + inverse_word(prefix)


def reduce_word(word):
    result = []
    for letter in word:
        if result and result[-1] == -letter:
            result.pop()
        else:
            result.append(letter)
    return result


def check_free_word():
    # Label the six horizontal bonds left-to-right and then bottom-to-top.
    # Label the six vertical bonds bottom-to-top, sweeping across each row.
    a, b, c, d, e, f, g, h, i, j, k, l = range(1, 13)
    lower_left = [a, h, -c, -g]
    lower_right = [b, i, -d, -h]
    upper_left = [c, k, -e, -j]
    upper_right = [d, l, -f, -k]
    glued = (
        conjugate_word([a], lower_right)
        + lower_left
        + conjugate_word([g, c], upper_right)
        + conjugate_word([g], upper_left)
    )
    boundary = [a, b, i, l, -f, -e, -j, -g]
    assert reduce_word(glued) == boundary
    return len(boundary)


def translate(site, axis, length, side):
    coordinates = list(site)
    coordinates[axis] = (coordinates[axis] + length) % side
    return tuple(coordinates)


def link_field(side, kind):
    quarter_turn = (0, -1, 1, 0)
    reflection = (-1, 0, 0, 1)
    rotation = IDENTITY
    group = []
    for _ in range(4):
        group.extend((rotation, multiply(rotation, reflection)))
        rotation = multiply(rotation, quarter_turn)
    assert len(set(group)) == 8
    assert multiply(quarter_turn, reflection) != multiply(reflection, quarter_turn)

    state = 1729
    links = {}
    for site in product(range(side), repeat=4):
        for axis in range(4):
            if kind == "mixed":
                # Use high-order bits of a deterministic 32-bit generator.
                state = (1664525 * state + 1013904223) % (1 << 32)
                matrix = group[state >> 29]
            elif kind == "elementary minus identity":
                parity = sum(site[:axis]) % 2
                matrix = MINUS_IDENTITY if parity else IDENTITY
            elif kind == "doubled minus identity":
                parity = (site[axis] % 2 == 0) * sum(x // 2 for x in site[:axis])
                matrix = MINUS_IDENTITY if parity % 2 else IDENTITY
            else:
                raise ValueError(kind)
            links[site, axis] = matrix
    return links


def plaquette_values(links, sites, spacing, side):
    values = {}
    for site in sites:
        for mu, nu in combinations(range(4), 2):
            right = translate(site, mu, spacing, side)
            top = translate(site, nu, spacing, side)
            bottom_edge = links[site, mu]
            left_edge = links[site, nu]
            top_edge = links[top, mu]
            right_edge = links[right, nu]
            via_right = multiply(bottom_edge, right_edge)
            via_top = multiply(left_edge, top_edge)
            loop = multiply(via_right, transpose(via_top))
            value = norm_squared_of_sum(IDENTITY, loop)
            assert value == norm_squared_of_sum(via_right, via_top)
            # The opposite diagonal connects the two intermediate sites.
            via_origin = multiply(transpose(bottom_edge), left_edge)
            via_far_corner = multiply(right_edge, transpose(top_edge))
            assert value == norm_squared_of_sum(via_origin, via_far_corner)
            values[site, mu, nu] = value
    return values


def check_field(kind, side=8):
    assert side % 4 == 0 and side >= 8
    sites = list(product(range(side), repeat=4))
    links = link_field(side, kind)
    coarse = {
        (site, axis): multiply(matrix, links[translate(site, axis, 1, side), axis])
        for (site, axis), matrix in links.items()
    }
    fine_values = plaquette_values(links, sites, 1, side)
    coarse_values = plaquette_values(coarse, sites, 2, side)
    fine_sum = sum(fine_values.values())
    coarse_sum = sum(coarse_values.values())
    local_slack = None
    incidences = 0
    for (site, mu, nu), coarse_value in coarse_values.items():
        right = translate(site, mu, 1, side)
        top = translate(site, nu, 1, side)
        opposite = translate(right, nu, 1, side)
        fine_subtotal = sum(
            fine_values[corner, mu, nu] for corner in (site, right, top, opposite)
        )
        slack = 5 * (fine_subtotal + coarse_value) - 8
        assert slack >= 0
        local_slack = slack if local_slack is None else min(local_slack, slack)
        incidences += fine_subtotal
    volume = len(sites)
    assert incidences == 4 * fine_sum
    assert 5 * (4 * fine_sum + coarse_sum) >= 48 * volume
    if kind == "elementary minus identity":
        assert (fine_sum, coarse_sum) == (0, 48 * volume)
    elif kind == "doubled minus identity":
        assert coarse_sum == 0 and fine_sum > 0
    print(f"{kind}: fine={fine_sum}, doubled={coarse_sum}, minimum slack={local_slack}")


def check_constants():
    a = 8
    a1 = a * a - 8
    a2 = a1 * a1 - 8
    fine_coefficient = Fraction(1, 8 * a**4)
    coarse_coefficient = Fraction(1, 16 * a1**4)
    assert fine_coefficient >= 4 * coarse_coefficient
    gain = Fraction(48, 5) * coarse_coefficient
    assert gain == Fraction(3, 5 * 56**4)
    assert (a1, a2) == (56, 3128)
    print(f"first two parameters: {a1}, {a2}; entropy gain: {gain}")


def step(point, letter):
    point = list(point)
    point[abs(letter) - 1] += 1 if letter > 0 else -1
    return tuple(point)


def boundary_chain(word, origin=(0, 0, 0, 0)):
    """Signed coefficient of every lattice bond, oriented toward positive axes."""
    chain = Counter()
    point = origin
    for letter in word:
        following = step(point, letter)
        start = point if letter > 0 else following
        chain[start, abs(letter)] += 1 if letter > 0 else -1
        point = following
    return chain, point


def fill_word(word):
    """Slide a letter to its inverse; each orthogonal transposition sweeps a face."""
    origin = (0, 0, 0, 0)
    remaining = reduce_word(word)
    faces = []
    while remaining:
        first = remaining[0]
        inverse_at = remaining.index(-first, 1)
        prefix = origin
        for crossing in remaining[1:inverse_at]:
            if abs(first) != abs(crossing):
                # The old two steps minus the exchanged steps is this face.
                faces.append((prefix, [first, crossing, -first, -crossing]))
            prefix = step(prefix, crossing)
        remaining = reduce_word(remaining[1:inverse_at] + remaining[inverse_at + 1 :])
    return faces


def check_closed_walks():
    directions = (1, -1, 2, -2, 3, -3, 4, -4)
    origin = (0, 0, 0, 0)
    expected = {4: 168, 6: 5120}
    for length, count in expected.items():
        histogram = Counter()
        for prefix in product(directions, repeat=length - 1):
            _, end = boundary_chain(prefix)
            if sum(abs(value) for value in end) != 1:
                continue
            axis = next(i for i, value in enumerate(end) if value)
            word = list(prefix) + [-(axis + 1) * end[axis]]
            chain, final = boundary_chain(word)
            assert final == origin
            faces = fill_word(word)
            assert len(faces) <= length * length // 4
            if length == 4:
                assert len(faces) <= 1
            for start, face in faces:
                contribution, finish = boundary_chain(face, start)
                assert start == finish
                chain.subtract(contribution)
            assert all(coefficient == 0 for coefficient in chain.values())
            histogram[len(faces)] += 1
        assert sum(histogram.values()) == count
        if length == 4:
            assert dict(histogram) == {0: 120, 1: 48}
        print(f"closed {length}-step words by filling size: {sorted(histogram.items())}")


def check_extremizer_margin():
    a = 8
    a1 = a * a - 8
    q = Fraction(8, a1)
    leading = Fraction(256, a1**4)
    series_ratio = Fraction(8, 6) ** 3 * q**2
    assert series_ratio < Fraction(1, 20)
    tail = Fraction(20, 19) * Fraction(6**3, 64) * q**6
    loss = Fraction(1, 2 * a**4)
    assert leading + tail < loss
    print(f"four-step ceiling: {leading}, even-tail ceiling: {tail}")
    print(f"coefficient slack against the parent loss: {loss - leading - tail}")


if __name__ == "__main__":
    print(f"reduced doubled-plaquette boundary length: {check_free_word()}")
    for field_kind in ("mixed", "elementary minus identity", "doubled minus identity"):
        check_field(field_kind)
    check_constants()
    check_closed_walks()
    check_extremizer_margin()
