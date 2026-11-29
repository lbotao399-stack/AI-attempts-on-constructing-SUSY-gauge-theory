"""Exact corner-rooted W5 affine predictor and tree-gauge replay."""

from fractions import Fraction
from itertools import combinations, product


def step(point, axis, count=1):
    target = list(point)
    target[axis] += count
    return tuple(target)


def root_path_sum(fine, root, offset):
    point = root
    total = Fraction()
    for axis, count in enumerate(offset):
        for _ in range(count):
            total += fine(point, axis)
            point = step(point, axis)
    return total


def predictor(fine, block, axis, offsets):
    root = tuple(3 * x for x in block)
    next_root = step(root, axis, 3)
    result = Fraction()
    for offset in offsets:
        start = tuple(x + r for x, r in zip(root, offset))
        result += root_path_sum(fine, root, offset)
        result += sum(fine(step(start, axis, n), axis) for n in range(3))
        result -= root_path_sum(fine, next_root, offset)
    return result / len(offsets)


def curl(field, point, first, second):
    return (field(point, first) + field(step(point, first), second)
            - field(step(point, second), first) - field(point, second))


def main():
    offsets = tuple(product(range(3), repeat=4))
    roots = tuple(product((-1, 0, 1), repeat=4))
    origin = (0,) * 4
    checks = 0
    for first, second in combinations(range(4), 2):
        def affine(point, axis):
            return Fraction(point[first], 9) if axis == second else Fraction()

        error = tuple(predictor(affine, origin, axis, offsets)
                      for axis in range(4))
        assert error[first] == Fraction(-1, 3)
        assert error[second] == Fraction(1, 3)

        def corrected(point, axis):
            return affine(point, axis) - error[axis] / 3

        def gauge(point):
            root = tuple(3 * (x // 3) for x in point)
            offset = tuple(x - r for x, r in zip(point, root))
            return root_path_sum(corrected, root, offset)

        def rooted(point, axis):
            return corrected(point, axis) + gauge(point) - gauge(step(point, axis))

        for block in roots:
            for axis in range(4):
                target = block[first] if axis == second else 0
                assert predictor(rooted, block, axis, offsets) == target
                checks += 1
            root = tuple(3 * x for x in block)
            for i, j in combinations(range(4), 2):
                target = Fraction((i, j) == (first, second), 9)
                assert curl(rooted, root, i, j) == target
                checks += 1
    print(f"Verified {checks} exact affine W5 predictor and curvature identities.")


if __name__ == "__main__":
    main()
