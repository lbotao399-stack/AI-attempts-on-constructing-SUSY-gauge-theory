"""Count face occurrences in the two kinds of sorted three-endpoint routes."""

from collections import Counter
from itertools import permutations, product


def endpoint(start, segments):
    current = list(start)
    for axis, steps in segments:
        current[axis] += steps
    return tuple(current)


def segments(start, stop, order):
    return [(axis, stop[axis] - start[axis]) for axis in order]


def count_swaps(start, runs, order, side):
    priority = {axis: index for index, axis in enumerate(order)}
    plane_count = Counter()
    face_count = Counter()
    for index in range(1, len(runs)):
        j = index
        while j and priority[runs[j - 1][0]] > priority[runs[j][0]]:
            corner = endpoint(start, runs[:j - 1])
            (left, first), (right, second) = runs[j - 1:j + 1]
            plane = tuple(sorted((left, right)))
            plane_count[plane] += 1
            for i, k in product(range(min(0, first), max(0, first)),
                                range(min(0, second), max(0, second))):
                lower = list(corner)
                lower[left] += i
                lower[right] += k
                assert all(0 <= value < side for value in lower)
                assert lower[left] + 1 < side and lower[right] + 1 < side
                face_count[(plane, tuple(lower))] += 1
            runs[j - 1], runs[j] = runs[j], runs[j - 1]
            j -= 1
    assert max(plane_count.values(), default=0) <= 2
    assert max(face_count.values(), default=0) <= 2
    assert plane_count.total() <= 12
    assert face_count.total() <= 12 * (side - 1)**2
    return plane_count.total(), max(face_count.values(), default=0)


def main():
    if not __debug__:
        raise RuntimeError("Enable combinatorial checks")
    side = 5
    points = ((0, 1, 4, 3), (4, 4, 0, 2), (1, 0, 3, 4))
    orders = tuple(permutations(range(4)))
    cases = 0
    largest_swaps = largest_multiplicity = 0
    for x, y, z in permutations(points):
        for original, other in product(orders, repeat=2):
            for first, second in ((original, other), (other, original)):
                runs = segments(x, y, first) + segments(y, z, second)
                swaps, multiplicity = count_swaps(x, runs, original, side)
                assert [axis for axis, steps in runs] == [i for i in original for _ in range(2)]
                assert endpoint(x, runs) == z
                for i in original:
                    assert sum(steps for axis, steps in runs if axis == i) == z[i] - x[i]
                cases += 1
                largest_swaps = max(largest_swaps, swaps)
                largest_multiplicity = max(largest_multiplicity, multiplicity)
    assert (cases, largest_swaps, largest_multiplicity) == (6912, 12, 2)
    print(f"{cases} ordered triangles: maximum {largest_swaps} swaps, "
          f"{largest_multiplicity} occurrences of one lifted face")


if __name__ == "__main__":
    main()
