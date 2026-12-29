"""Draw the limiting SQCD scalar law of mesons.md, without Markov chains.

Example: python3 -I -B mesons.py 3 4 --volume 16 --samples 1000
Rows are colors of Q. Columns are colors of tilde Q. Both fields already
include sqrt(t). This is the frozen-cutoff t -> 0 distribution, not an
algorithm for the original nonzero-t gauge and fermion integral.
"""
import argparse
from bisect import bisect_right
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement
from math import comb, factorial, prod

import numpy as np


def integer_det(a):
    """Fraction-free leading-minor elimination for the Pascal minors."""
    a = [list(row) for row in a]
    prev = 1
    for j in range(len(a)-1):
        pivot = a[j][j]
        if pivot <= 0:
            raise ArithmeticError("positive leading minors required")
        for r in range(j+1, len(a)):
            for s in range(j+1, len(a)):
                value = a[r][s]*pivot - a[r][j]*a[j][s]
                a[r][s], rem = divmod(value, prev)
                if rem:
                    raise ArithmeticError("inexact division")
        prev = pivot
    return a[-1][-1]


@lru_cache(maxsize=32)
def mixture(n, f):
    """Return (partition, integer weight) tuples, SU(n), f >= n."""
    if n < 2 or f < n:
        raise ValueError("requires f >= n >= 2")
    a = f-n
    values = []
    for increasing in combinations_with_replacement(range(a+1), n):
        lam = increasing[::-1]
        ks = sum(lam)
        power = n*a-ks
        d = integer_det([[comb(a, r) if 0 <= (r := lam[i]+j-i) <= a else 0
                          for j in range(n)] for i in range(n)])
        num = prod(lam[i]-lam[j]+j-i for i in range(n) for j in range(i+1, n))
        dim, rem = divmod(num, prod(factorial(j) for j in range(n)))
        if rem or d <= 0:
            raise ArithmeticError("invalid partition multiplicity")
        weight = (d*dim*factorial(power)*prod(factorial(f-i-1+lam[i]) for i in range(n))
                  * 2**power * n**ks)
        values.append((lam, weight))
    return tuple(values)


def _frame(rng, n, k):
    """Complex Haar frame with k columns in n dimensions."""
    z = rng.standard_normal((n, k)) + 1j*rng.standard_normal((n, k))
    u, r = np.linalg.qr(z, mode="reduced")
    d = r.diagonal()
    return u*(d/abs(d))


def _index(rng, cumulative):
    """Integer categorical choice, independent of float rounding of weights."""
    upper = cumulative[-1]
    bits = (upper-1).bit_length()
    while True:
        x = int.from_bytes(rng.bytes((bits+7)//8), "little") & ((1 << bits)-1)
        if x < upper:
            return bisect_right(cumulative, x)


class ScalarLaw:
    """Finite-mixture representation of the limiting rescaled scalar law.

    For SU(n), f >= n the table contains comb(f, n) terms. The caller
    controls the size. Numerical QR, Cholesky and continuous draws are NumPy.
    """

    def __init__(self, n, f, volume, *, special=True, seed=None):
        if (not isinstance(n, int) or not isinstance(f, int) or n < 1+int(special)
                or f < 1 or not np.isfinite(volume) or volume <= 0):
            raise ValueError("positive ranks and volume required, SU needs n >= 2")
        self.n, self.f, self.volume = n, f, volume
        self.special = special
        self.rng = np.random.default_rng(seed)
        if f >= n and special:
            self.parts, weights = zip(*mixture(n, f))
            self.cumulative = tuple(accumulate(weights))

    @property
    def shape(self):
        n, f = self.n, self.f
        return f*f if f < n else 2*n*f - n*n + int(self.special)

    def draw(self):
        """Return (Q, tilde Q) in one scalar frame, with the full orientation."""
        rng, n, f, v = self.rng, self.n, self.f, self.volume
        if f < n:
            z = rng.standard_normal((f, f)) + 1j*rng.standard_normal((f, f))
            s = np.linalg.svd(z, compute_uv=False)/(2*np.sqrt(v))
            shared = _frame(rng, n, f)*s
            q, p = shared @ _frame(rng, f, f), shared @ _frame(rng, f, f)
        else:
            if self.special:
                lam = self.parts[_index(rng, self.cumulative)]
                c = rng.gamma(n*(f-n)-sum(lam)+1, 1/(n*v))
            else:
                lam, c = (f-n,)*n, 0.
            l = np.zeros((n, n), complex)
            ix = np.tril_indices(n, -1)
            count = len(ix[0])
            l[ix] = ((rng.standard_normal(count)+1j*rng.standard_normal(count))
                     / (2*np.sqrt(v)))
            l[np.diag_indices(n)] = np.sqrt(rng.gamma(
                [f-i+lam[i] for i in range(n)], 1/(2*v)))
            u = _frame(rng, n, n)
            higher = np.linalg.cholesky(l @ l.conj().T + c*np.eye(n)) if c else l
            q = u @ higher @ _frame(rng, f, n).conj().T
            p = u @ l @ _frame(rng, f, n).conj().T
            if self.special and rng.integers(2):
                q, p = p, q
        return q, p.conj().T


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("colors", type=int)
    parser.add_argument("flavors", type=int)
    parser.add_argument("--volume", type=int, default=16)
    parser.add_argument("--samples", type=int, default=1000)
    parser.add_argument("--seed", type=int, default=305)
    parser.add_argument("--unitary", action="store_true", help="U(n) in place of SU(n)")
    args = parser.parse_args()
    if args.samples < 1:
        parser.error("need at least one sample")
    law = ScalarLaw(args.colors, args.flavors, args.volume,
                    special=not args.unitary, seed=args.seed)
    radii, traces = [], []
    worst = 0.
    for _ in range(args.samples):
        q, anti = law.draw()
        a = q @ q.conj().T
        b = anti.conj().T @ anti
        c = np.trace(a-b).real/law.n if law.special else 0.
        worst = max(worst, np.linalg.norm(a-b-c*np.eye(law.n)))
        radii.append(law.volume*np.trace(a+b).real)
        traces.append(np.sum(np.linalg.svd(anti @ q, compute_uv=False)))
    print(f"Frozen-cutoff scalar law over {args.samples} samples, seed {args.seed}")
    print(f"t R^2 mean {np.mean(radii):.6g}, variance {np.var(radii):.6g}, "
          f"target {law.shape} for both")
    print(f"Mean sum of meson singular values {np.mean(traces):.6g}")
    print(f"Maximum D-flat matrix residual {worst:.4g}")


if __name__ == "__main__":
    main()
