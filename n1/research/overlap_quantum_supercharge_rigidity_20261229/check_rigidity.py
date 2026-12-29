"""Finite checks of rigidity.md: no freedom at order n >= 2, two solutions at n = 1, and the fans from Q^2 = 0 alone.

    python3 -I -B check_rigidity.py [--jobs 4]
"""
import argparse
import hashlib
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
FANS = HERE.parent / "overlap_bf_quadratic_jets_20261229"
PINS = {"pure_bf.py": "b227d73ebfb83f299673363ddc4e6bf970c131acaa12b89eb3eb67deae7ad33c", "fans.py": "3d6067468f11cc1a9579128fa9c16152b5b123cf74bf2e206d76ff45764fe2d5"}
for name, want in PINS.items():
    if hashlib.sha256((FANS/name).read_bytes()).hexdigest() != want:
        raise SystemExit(f"{name} differs from the version that was compared")
sys.path[:0] = [str(HERE), str(FANS)]

from fans import fan, fan_word  # noqa: E402
from pure_bf import combine  # noqa: E402
from solve import P, SU2, SU3, freedom, kernel, mod, solve, value, words  # noqa: E402


def homogeneous(algebra, n, top):
    """Solutions on inputs of order <= k, for each k <= top, of the equations up to order top."""
    e = solve(algebra, n, top)
    return [freedom(algebra, n, k, e) for k in range(top+1)]


def forced(n, top):
    """Solve d_0 Q_n + Q_n d_0 = -(sum of products of lower fans). Compare every coefficient with the fan formula."""
    def source(w):
        return combine(*((-1, fan(j, fan_word(n-j, w, False), False)) for j in range(1, n)))
    e = solve(SU2, n, top, source)
    assert not e.bad, "inconsistent"
    count = 0
    for order in range(top+1):
        for w in words(SU2, n, order):
            if len(w) == n+1:
                mine, graph = kernel(SU2, w), fan_word(n, w, False)
                for out in mine.keys() | graph.keys():
                    v = value(mine.get(out, {}), e)
                    assert v is not None, "coefficient not determined"
                    assert v == mod(graph.get(out, 0)), "coefficient differs from the fan"
                    count += 1
    return count


CASES = [
    ("SU(2) order 1, jets <= 4", homogeneous, (SU2, 1, 4), [2, 2, 2, 2, 8]),
    ("SU(2) order 2, jets <= 2", homogeneous, (SU2, 2, 2), [0, 0, 0]),
    ("SU(2) order 3, jets <= 1", homogeneous, (SU2, 3, 1), [0, 0]),
    ("SU(2) order 4, jets  = 0", homogeneous, (SU2, 4, 0), [0]),
    ("SU(3) order 1, jets <= 1", homogeneous, (SU3, 1, 1), [2, 4]),
    ("SU(3) order 2, jets  = 0", homogeneous, (SU3, 2, 0), [0]),
    ("Q_2 from Q_1, jets <= 2", forced, (2, 2), 6225),
    ("Q_3 from Q_1, Q_2, jets <= 1", forced, (3, 1), 2922),
    ("Q_4 from Q_1, Q_2, Q_3, jets = 0", forced, (4, 0), 360),
]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=4)
    jobs = ap.parse_args().jobs
    print("prime", P)
    with ProcessPoolExecutor(jobs) as pool:
        runs = [pool.submit(fn, *args) for _, fn, args, _ in CASES]
        for (name, _, _, want), run in zip(CASES, runs):
            got = run.result()
            if got != want:
                raise SystemExit(f"FAIL {name}: {got}, expected {want}")
            print(name, got, flush=True)
    print("PASS")


if __name__ == "__main__":
    main()
