"""Replay outward-rounded spatial floors and the exact scalar temporal comparison."""
from fractions import Fraction
import lzma
from pathlib import Path


SCALE = 10**12


def cycle_above(values, level):
    """Sylvester test for the scaled periodic half-Laplacian plus diagonal."""
    assert len(values) >= 3
    diagonal = [SCALE + v - level for v in values]
    bond = SCALE // 2
    edge_square = bond**2
    previous, current = 1, diagonal[0]
    for value in diagonal[1:-1]:
        if current <= 0:
            return False
        previous, current = current, value * current - edge_square * previous
    if current <= 0:
        return False
    path = diagonal[-1] * current - edge_square * previous
    older, interior = 1, diagonal[1]
    for value in diagonal[2:-1]:
        older, interior = interior, value * interior - edge_square * older
    return path - edge_square * interior - 2 * bond**len(values) > 0


def cycle_floor(values):
    lo, hi = min(values) - 1, sum(values) // len(values) + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if cycle_above(values, mid):
            lo = mid
        else:
            hi = mid
    assert cycle_above(values, lo) and not cycle_above(values, hi)
    return Fraction(lo, SCALE)


def replay(path):
    blocks = lzma.decompress(path.read_bytes()).decode().splitlines()
    groups = {}
    cursor = 0
    while cursor < len(blocks):
        method, *header = blocks[cursor].split()
        assert method == "boxes"
        n, seed, hot, sweeps, length, count = map(int, header)
        assert n in (36, 45, 54, 72) and hot in (0, 1) and n % length == 0
        assert count == n * (n // length)**3
        floors = []
        for t in range(n):
            tag, time, worst, chosen, value = blocks[cursor + t + 1].split()
            assert tag == "slice_floor" and int(time) == t
            assert 0 <= int(worst) < count and int(worst) % n == t
            floor = Fraction(float.fromhex(value))
            assert 0 <= floor <= Fraction(int(chosen), 1024)
            floors.append(floor)
        key = (n, seed, hot, sweeps)
        bins = groups.setdefault(key, {})
        assert length not in bins
        bins[length] = floors
        cursor += n + 1
    for (n, seed, hot, sweeps), bins in sorted(groups.items()):
        for length, per_slice in sorted(bins.items()):
            g = max(min(per_slice), cycle_floor([int(v * SCALE) for v in per_slice]))
            h = g - Fraction(1, 2592)
            second = 3 * h / (1 + h)
            print(n, seed, hot, sweeps, length, g * 10**6 // 1,
                  second * 10**6 // 1, second > Fraction(1, 72))
    return groups


if __name__ == "__main__":
    # A constant potential is the lowest eigenvalue on any periodic cycle.
    for n in (3, 4, 9, 36):
        assert cycle_above([9123] * n, 9122)
        assert not cycle_above([9123] * n, 9123)
    # Three sites, potential (0,0,5), lowest eigenvalue (13-sqrt(129))/4.
    exact_test = [0, 0, 5 * SCALE]
    # Matrix on vectors (s,s,t): (s/2-t/2, -s+6t).
    # Its lower eigenvalue is (13-sqrt(129))/4.
    test_level = cycle_floor(exact_test)
    assert 0 < 13 - 4 * test_level and (13 - 4 * test_level)**2 > 129
    assert (13 - 4 * (test_level + Fraction(1, SCALE)))**2 <= 129
    replay(Path(__file__).with_name("neumann_fields.xz"))
