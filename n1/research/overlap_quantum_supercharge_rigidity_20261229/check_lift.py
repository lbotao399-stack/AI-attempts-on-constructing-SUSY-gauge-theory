"""SU(N) in full colour at p^w q^w: the words of Theorem J with 2k ghosts and b = w-k letters b survive, as Proposition K of
exponents.md says, and there is no other class with an even number of ghosts at the places computed.

    python3 -I -B check_lift.py             # SU(3) at w = 2, 3 and SU(4) at w = 2, 3, 4; under a minute, needs g++
    python3 -I -B check_lift.py --long      # also SU(4) at w = 5, some minutes with --threads 24

The one-loop pages come from colour.cpp, ranks modulo a prime. The program also checks that every tree class at these places is
seen on the Cartan subalgebra.
"""
import argparse
import subprocess
import tempfile
from pathlib import Path


def expected(N, w):
    """(2k, w-k) -> coefficient of t^b in (1-t^(N-k))/((1-t^N)(1-t)...(1-t^k)), formula (5)."""
    out = {}
    for k in range(1, N):
        b = w-k
        if b < 0:
            continue
        ways = [1]+[0]*b
        for part in range(1, k+1):
            for i in range(part, b+1):
                ways[i] += ways[i-part]
        ways = [x-(ways[i-N+k] if i >= N-k else 0) for i, x in enumerate(ways)]
        for i in range(N, b+1):
            ways[i] += ways[i-N]
        n = ways[b]
        if n:
            out[2*k, b] = n
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--threads", type=int, default=8)
    parser.add_argument("--long", action="store_true")
    a = parser.parse_args()
    good = True
    with tempfile.TemporaryDirectory() as folder:
        program = str(Path(folder)/"colour")
        subprocess.run(["g++", "-O3", "-march=native", "-fopenmp", "-o", program, str(Path(__file__).resolve().parent/"colour.cpp")],
                       check=True)
        for N, w in ((3, 2), (3, 3), (4, 2), (4, 3), (4, 4))+((4, 5),)*a.long:
            text = subprocess.run([program, str(N), str(w), str(w)], check=True, capture_output=True, text=True,
                                  env={"OMP_NUM_THREADS": str(a.threads), "OMP_WAIT_POLICY": "passive"}).stdout
            rows = [[int(x) for x in line.split()] for line in text.splitlines()]
            even = {(r, b): page for r, b, _, _, _, page in rows if page and r % 2 == 0}
            seen = all(tree == rank for _, _, _, tree, rank, _ in rows)
            right = bool(rows) and seen and even == expected(N, w)
            good &= right
            print("PASS" if right else "FAIL", f"SU({N}), p^{w} q^{w}: even classes (ghosts, b) {even}", flush=True)
    print("PASS all" if good else "FAIL")
    return 0 if good else 1


if __name__ == "__main__":
    raise SystemExit(main())
