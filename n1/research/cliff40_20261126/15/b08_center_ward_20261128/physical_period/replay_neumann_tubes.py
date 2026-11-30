"""Verify the weakest temporal column and compare with the negative running mass."""
from fractions import Fraction
import lzma
from pathlib import Path


def log_lower(n):
    def series(x):
        v = (x - 1) / (x + 1)
        return 2 * sum(v**(2*j+1)/(2*j+1) for j in range(12))

    k = n.bit_length() - 1
    return k * series(Fraction(2)) + series(Fraction(n, 2**k))


def check_witness(rows):
    potential, vector = [], []
    for t, row in enumerate(rows):
        tag, time, v, w = row.split()
        assert tag == "tube_row" and int(time) == t
        potential.append(int(v))
        vector.append(int(w))
    scale = 2**20
    assert all(0 <= v <= scale for v in potential)
    assert all(1 <= v <= 2**27 for v in vector)
    n = len(rows)
    floor = min(scale + potential[i] -
                Fraction(scale*(vector[i-1]+vector[(i+1) % n]), 2*vector[i])
                for i in range(n))
    return max(min(potential), floor // 1)


def replay(path):
    seen = set()
    for group in lzma.decompress(path.read_bytes()).decode().split("tubes ")[1:]:
        header, *rows = group.splitlines()
        n, seed, hot, sweeps, side, columns, worst, bound = map(int, header.split())
        assert len(rows) == n and n % 9 == 0 and n % side == 0
        assert 0 <= worst < columns == (n // side)**3
        assert hot in (0, 1) and seed == 30000000 + 100*n + hot and sweeps == 48
        assert (n, hot) not in seen
        seen.add((n, hot))
        assert check_witness(rows) == bound
        g = Fraction(bound, 2**20)
        h = g - Fraction(1, 2592)
        beta_lower = 4 * log_lower(n)
        endpoint = beta_lower * (g-Fraction(1, 215))
        assert endpoint > 0
        print(n, hot, side, bound, 10**6 * 3*h/(1+h) // 1,
              10**5 * endpoint // 1, endpoint > Fraction(12, 25))
    return seen


def replay_tilings(path):
    fields = {}
    for group in lzma.decompress(path.read_bytes()).decode().split("tiling ")[1:]:
        header, *rows = group.splitlines()
        off, token, *data = header.split()
        n, seed, hot, sweeps, side, columns, worst, bound = map(int, data)
        assert token == "tubes" and n % side == 0 and n % 9 == 0 and len(rows) == n
        assert 0 <= worst < columns == (n // side)**3 and int(off) in range(side)
        assert seed == 30000000 + 100*n + hot and hot in (0, 1) and sweeps == 48
        assert check_witness(rows) == bound
        bounds = fields.setdefault((n, hot, side), {})
        assert int(off) not in bounds
        bounds[int(off)] = bound
    for (n, hot, side), bounds in sorted(fields.items()):
        assert bounds.keys() == set(range(side))
        g = Fraction(sum(bounds.values()), side * 2**20)
        h = g - Fraction(12, 25) / (4 * log_lower(n))
        assert g > 0
        print(n, hot, side, "massless floor", g,
              "running second floor in millionths", 10**6 * (3*h/(1+h)) // 1 if h>0 else 0,
              "passes", h > Fraction(1, 215))
    return {(n, hot) for n, hot, _ in fields}


if __name__ == "__main__":
    results = replay(Path(__file__).with_name("neumann_tubes.xz"))
    assert results == {(n, hot) for n in (36, 45, 54, 72, 81, 90, 108) for hot in (0, 1)}

    assert replay_tilings(Path(__file__).with_name("neumann_diagonal.xz")) == results
