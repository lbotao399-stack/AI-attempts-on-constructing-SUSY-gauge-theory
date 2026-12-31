"""Ordinary Majorana products at fixed SU(2) backgrounds with their own means.

Use the Fourier symbols in the frozen TimeForms check. Compute positions by
an independent inverse FFT, with an antiperiodic extension in each direction.
These are finite Gaussian tests. Open-color factors are diagnostic probes.
"""
from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import subprocess
import os

for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np


def frozen():
    here = Path(__file__).resolve().parent
    path = "d12a178d66ca474d71ad8514ad8ad22c77859fc5:check_seam.py"
    code = subprocess.check_output(["git", "show", path], cwd=here)
    if sha256(code).hexdigest() != "f53bdfc662d7bbc2ab37994d8c417d13fa2bc45a3f30d30aea4f8c51b64c952b":
        raise SystemExit("FAIL frozen finite symbols")
    env = {"__name__": "timeforms_symbols"}
    exec(compile(code, path, "exec"), env)
    return env


base = frozen()
N, C = base["N"], base["C"]
check, compare = base["require"], base["compare"]


def trial(case, m, rng):
    e, q = base["wilson"](case)
    b = base["mass"](base["dirac"](q, np.sign(e)), m)
    p = np.linalg.inv(b) @ C
    check(base["skew"](p) < 3e-9, "skew AP symbol")
    grid = np.fft.ifftn(p.reshape((N,)*4+(12, 12)), axes=(0, 1, 2, 3))
    grid *= np.exp(1j*np.pi*np.sum(np.indices((N,)*4), axis=0)/N)[..., None, None]

    @lru_cache(None)
    def matrix(d):
        s = (-1)**sum(x//N for x in d)
        return s*grid[tuple(x % N for x in d)]

    for _ in range(18):
        d = tuple(map(int, rng.integers(-2*N, 2*N, 4)))
        direct = (np.prod(base["PHASE"]**d, axis=1)[:, None, None]*p).mean(0)
        compare(matrix(d), direct, "AP extension of the FFT")

    def pair(a, b):
        x, i = a
        y, j = b
        return matrix(tuple(r-s for r, s in zip(x, y)))[i, j]

    @lru_cache(None)
    def wick(parts):
        if not parts:
            return 1
        if len(parts) % 2:
            return 0
        return sum((-1)**(j+1)*pair(parts[0], parts[j])*wick(parts[1:j]+parts[j+1:])
                   for j in range(1, len(parts)))

    def centered(w):
        out = 0j
        for mask in product((0, 1), repeat=len(w)):
            f, a = (), 1
            for keep, part in zip(mask, w):
                if keep:
                    f += part
                else:
                    a *= -wick(part)
            out += a*wick(f)
        return out

    def draw(axis, top, sizes):
        out = ()
        for k in sizes:
            x = list(map(int, rng.integers(0, N, 4)))
            x[axis] = x[axis]//2 + (N//2 if top else 0)
            j = int(rng.integers(12))
            # Include bilinears with a nonzero one-point contraction.
            r = int(np.argmax(abs(C[j])))
            out += (tuple((tuple(x), t) for t in (j, r)[:k]),)
        return out

    def move(a, delta, axis):
        return tuple(tuple((tuple(z+delta*(l == axis) for l, z in enumerate(x)), i)
                           for x, i in part) for part in a)

    n = changed = order = mixed = 0
    worst = 0.
    for axis in range(4):
        for sizes in [((2,), (2,)), ((2, 2), (2,)), ((2, 2), (2, 2)),
                      ((1,), (1,)), ((1, 2), (2, 1)), ((1,), (2,))]:
            for _ in range(6):
                u, v = draw(axis, True, sizes[0]), draw(axis, False, sizes[1])
                u1 = move(u, -N//2, axis)
                v1 = move(v, N//2, axis)
                a, b = centered(v+u), centered(u1+v1)
                compare(a, b, "ordinary centered half swap", 5e-10)
                compare(centered(u), centered(u1), "ordinary one-sided shift")
                compare(centered(v), centered(v1), "ordinary opposite shift")
                worst = max(worst, abs(a-b))
                order += abs(a-centered(u+v)) > 1e-9
                changed += abs(a-wick(sum(v+u, ()))) > 1e-9
                if sizes == ((2,), (2,)):
                    x, y = v[0]
                    z, t = u[0]
                    compare(a, -pair(x, z)*pair(y, t)+pair(x, t)*pair(y, z),
                            "only the cross contractions remain")
                    mixed += 1
                n += 1
    return n, changed, order, mixed, worst


def main():
    rng = np.random.default_rng(700512)
    cases = [(0, 0.), (1, .04), (2, 0.), (3, .04)]
    data = [trial(i, m, rng) for i, m in cases]
    n, changed, order, mixed = (sum(x) for x in list(zip(*data))[:4])
    check(changed > 100, "centering controls")
    check(order > 10, "odd block order controls")
    print(f"PASS {n} swaps on four axes, {mixed} independent cross contractions, "
          f"{changed} center changes, {order} wrong orders, max error {max(x[-1] for x in data):.3g}")


if __name__ == "__main__":
    main()
