"""Integral bond counts and rational bounds for the one-coordinate conditioning."""

from collections import Counter
from fractions import Fraction


def matched_paths(period, pairs):
    counts = Counter()
    for center, direction in pairs:
        for offset in (-1, 0, 1):
            for distance in range(3):
                edge = (3 * center + offset + direction * distance + min(direction, 0)) % period
                counts[edge] += 1
    assert max(counts.values()) == 3


def check_period(period):
    size = period // 3
    planes = {0, period // 9}
    fixed_slabs = {value % period for value in (-1, 0, 1, *range(size - 2, size + 3))}
    for residue in set(range(3)) - {plane % 3 for plane in planes}:
        rotated = set(range(residue, size, 3))
        fixed = set(range(size)) - rotated
        assert planes <= fixed
        assert fixed_slabs.isdisjoint(3 * i for i in rotated)
        cut_starts = [k % period for i in rotated for k in (3 * i - 1, 3 * i)]
        assert len(set(cut_starts)) == len(cut_starts)
        assert not any(k in fixed_slabs and (k + 1) % period in fixed_slabs for k in cut_starts)
        for centers, other, degree, repeats in [(rotated, fixed, 2, 1), (fixed, rotated, 1, 2)]:
            pairs = [(i, d) for i in centers for d in (-1, 1) if (i + d) % size in other]
            assert Counter(i for i, _ in pairs) == Counter({i: degree for i in centers})
            assert Counter((i + d) % size for i, d in pairs) == Counter({j: repeats for j in other})
            matched_paths(period, pairs)


def main():
    for period in range(36, 514, 9):
        check_period(period)
    f = Fraction
    assert 18 < f(17, 4) ** 2
    floor = f(3) / (1 + (7 + f(17, 4)) ** 2)
    assert floor == f(48, 2041) < f(12, 173)
    massive = (1 - f(49, 5184)) * floor - f(6, 2592)
    assert massive == f(1423, 67824)
    assert massive - f(1, 48) == f(5, 33912)
    assert (massive - f(1, 48)) / (4 + massive - f(1, 24)) == f(10, 269893)
    print("All clover pins, matched paths and degrees passed at 54 periods. Signed threshold 10/269893.")


if __name__ == "__main__":
    main()
