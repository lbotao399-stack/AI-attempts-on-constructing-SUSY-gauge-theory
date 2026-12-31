"""Exact integer phase checks for W5 uniform flux, including periodic wraps."""

from collections import Counter
from itertools import product

BLOCK = 3
OFFSETS = list(product(range(BLOCK), repeat=4))


def shift(vertex, axis, sign, period):
    result = list(vertex)
    result[axis] = (result[axis] + sign) % period[axis]
    return tuple(result)


def root_word(offset):
    return [
        (axis, 1)
        for axis, count in enumerate(offset)
        for _ in range(count)
    ]


def path_phase(start, path, period, slope, constant):
    vertex = start
    exponent = 0
    for axis, sign in path:
        if sign < 0:
            vertex = shift(vertex, axis, -1, period)
        exponent += sign * (constant[axis] + (slope * vertex[0] if axis == 1 else 0))
        if sign > 0:
            vertex = shift(vertex, axis, 1, period)
    return vertex, exponent


def check_level(period, slope, constant, modulus):
    coarse = tuple(length // BLOCK for length in period)
    center_phase = (
        3 * constant[0] - 3 * slope,
        3 * constant[1] + 3 * slope,
        3 * constant[2],
        3 * constant[3],
    )
    for x1 in range(coarse[0]):
        root = (BLOCK * x1, 0, 0, 0)
        for axis in range(4):
            endpoint = shift((x1, 0, 0, 0), axis, 1, coarse)
            endpoint = tuple(BLOCK * value for value in endpoint)
            residuals = Counter()
            for offset in OFFSETS:
                walk = root_word(offset)
                path = walk + [(axis, 1)] * BLOCK + [
                    (j, -sign) for j, sign in reversed(walk)
                ]
                end, actual = path_phase(root, path, period, slope, constant)
                assert end == endpoint
                center = center_phase[axis]
                if axis == 1:
                    center += 9 * slope * x1
                residuals[(actual - center) % modulus] += 1
            wanted = (
                Counter((value % modulus for value in (-3 * slope, 0, 3 * slope)))
                if axis in (0, 1)
                else Counter({0: 1})
            )
            multiplier = 27 if axis in (0, 1) else 81
            assert residuals == Counter(
                {value: count * multiplier for value, count in wanted.items()}
            )
    return coarse, 9 * slope, center_phase


def main():
    period = (180, 18, 18, 18)
    modulus = period[0]
    cases = 0
    for n in (1, 2):
        first = check_level(period, n, (0, 0, 0, 0), modulus)
        assert first[1] == 9 * n
        assert first[2] == (-3 * n, 3 * n, 0, 0)
        second = check_level(*first, modulus)
        assert second[1] == 81 * n
        cases += 4 * 81 * (first[0][0] + second[0][0])
    print(f"PASS {cases} actual path exponents at two successive levels (including wraps)")


if __name__ == "__main__":
    main()
