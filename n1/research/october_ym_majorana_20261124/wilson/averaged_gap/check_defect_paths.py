"""Exact signed open-path expansion of a two-row complementary Pfaffian."""

from itertools import combinations
from pathlib import Path
import sys

from sympy import eye, zeros

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "october"))
from check_saturated_face_minor import pfaffian


def open_path(covariance, slots):
    """The first two positions are external; positions 2,3 then 4,5 form pairs."""
    def walk(left, current):
        first = left.index(current)
        ordered = [current, *left[:first], *left[first + 1:]]
        total = 0
        for j in range(1, len(ordered)):
            partner = ordered[j]
            factor = (-1) ** (first + j + 1) * covariance[slots[current], slots[partner]]
            if factor == 0:
                continue
            remaining = ordered[1:j] + ordered[j + 1:]
            if partner == 1:
                labels = [slots[pos] for pos in remaining]
                rest = pfaffian(covariance.extract(labels, labels))
            else:
                rest = walk(remaining, partner ^ 1)
            total += factor * rest
        return total

    return walk(list(range(len(slots))), 0)


def check(original, pairs):
    repaired = original.copy()
    for i, j in pairs:
        repaired[i, j] += 1
        repaired[j, i] -= 1
    body = pfaffian(repaired)
    assert body
    covariance = -repaired.inv()
    count = 0
    for i, j in combinations(range(original.rows), 2):
        value = 0
        for n in range(len(pairs) + 1):
            for subset in combinations(pairs, n):
                slots = [i, j, *(label for pair in subset for label in pair)]
                grouped = open_path(covariance, slots)
                assert grouped == pfaffian(covariance.extract(slots, slots))
                value += (-1) ** n * grouped
        keep = [x for x in range(original.rows) if x not in (i, j)]
        signed_minor = (-1) ** (i + j - 1) * pfaffian(original.extract(keep, keep))
        assert body * value == signed_minor
        count += 1
    return count


if __name__ == "__main__":
    pairs = [(0, 1), (2, 3), (4, 5)]
    total = 0
    for first in (0, 2):
        block = zeros(8)
        for i, entry in enumerate((first, -3, 4, 5)):
            block[2*i, 2*i+1], block[2*i+1, 2*i] = entry, -entry
        change = eye(8)
        for i in range(7):
            change[i, i+1] = i % 3 - 1
        change[0, 4], change[2, 7], change[1, 6] = 2, 1, -2
        original = change.T * block * change
        assert bool(pfaffian(original)) == bool(first)
        total += check(original, pairs)
    print(f"{total} signed complementary Pfaffians verified, including a singular body.")
