"""All-slot norm identities on paired wedges and the actual half-overlap."""
from collections import defaultdict
from itertools import combinations, product
from math import sqrt
import os
from pathlib import Path
from runpy import run_path
import unittest

for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np

op = run_path(str(Path(__file__).with_name("overlap.py")))


def exterior(columns):
    """Expand paired columns in a Fock basis using Gaussian integer arithmetic."""
    out = {0: 1+0j}
    for column in columns:
        curr = defaultdict(complex)
        for i, value in enumerate(column):
            for s, z in out.items():
                if s & (1 << i):
                    continue
                curr[s | (1 << i)] += (-1)**((s >> i).bit_count()) * z * value
        out = curr
        # Bound every partial by its 1-norm well below integer precision.
        assert sum(abs(a.real)+abs(a.imag) for a in out.values()) < 2**26
    return out


def coefficients(n, plus, ket):
    """Compute by applying each increasing word from right to left."""
    filled = sum(3 << (2*i) for i in plus)
    for s, c in ket.items():
        mask = 0
        for i in reversed(range(2*n)):
            pos = (i ^ 1) if i//2 in plus else i
            bit = 1 << pos
            if not (s ^ filled) & bit:
                continue
            mask |= 1 << i
            if i//2 in plus and i % 2 == 1:
                c = -c
            c *= (-1)**((s & (bit-1)).bit_count())
            s ^= bit
        assert s == filled
        yield mask, c


def powers(mask, n):
    return tuple(((mask >> (2*i)) & 3).bit_count() for i in range(n))


def mass(mask, c, plus, n):
    p = powers(mask, n)
    if 1 in p:
        return None
    b = (-1)**sum(p[i]//2 for i in range(n) if i not in plus)*c
    return tuple(k//2 for k in p), b


def paired(v):
    mate = [(-v[i ^ 1].conjugate() if i % 2 == 0 else v[i ^ 1].conjugate())
            for i in range(len(v))]
    return [v, mate]


def pf(a):
    phase, logabs = op["log_pfaffian"](a)
    return phase*np.exp(logabs)


def kernel_list(d, c, slots):
    k = ((np.linalg.inv(d)-np.eye(len(d))) @ c.T)[np.ix_(slots, slots)]
    out = {}
    for r in range(0, len(slots)+1, 2):
        for j in combinations(range(len(slots)), r):
            out[sum(1 << p for p in j)] = pf(k[np.ix_(j, j)])
    return out


class Tests(unittest.TestCase):
    def identity(self, n, plus, columns):
        ket = exterior(columns)
        lhs, beta = defaultdict(int), {}
        word = dict(coefficients(n, plus, ket))
        for mask, c in word.items():
            lhs[powers(mask, n)] += int(c.real)**2+int(c.imag)**2
            item = mass(mask, c, plus, n)
            if item is not None:
                key, b = item
                self.assertEqual(b.imag, 0)
                self.assertGreaterEqual(b.real, 0)
                beta[key] = int(b.real)
        rhs = defaultdict(int)
        for (k, x), (l, y) in product(beta.items(), repeat=2):
            rhs[tuple(a+b for a, b in zip(k, l, strict=True))] += x*y
        self.assertTrue(all(lhs[k] == rhs[k] for k in lhs.keys() | rhs.keys()))
        for region in range(1 << n):
            allowed = sum(3 << (2*i) for i in range(n) if (region >> i) & 1)
            norm = sum(int(z.real)**2+int(z.imag)**2 for m, z in word.items()
                       if m & ~allowed == 0)
            reading = sum(b for k, b in beta.items()
                          if all(t == 0 or (region >> i) & 1 for i, t in enumerate(k)))
            self.assertEqual(norm, reading**2)
        return word

    def test_unmatched(self):
        for n in range(1, 5):
            for k in range(1 << n):
                plus = {j for j in range(n) if k & (1 << j)}
                for bits in range(1 << n):
                    cols = []
                    for i in range(n):
                        if bits & (1 << i):
                            cols += paired([complex(t == 2*i) for t in range(2*n)])
                    word = self.identity(n, plus, cols)
                    self.assertEqual(word.get(0, 0), int(bits == k))

    def test_mixed(self):
        rng = np.random.default_rng(45435)
        n = 5
        for rep in range(5):
            plus = set(range(rep))
            for rank in range(n+1):
                cols = []
                for j in range(rank):
                    v = [complex(*k) for k in rng.integers(-1, 2, size=(2*n, 2))]
                    cols += paired(v)
                self.identity(n, plus, cols)

    def test_physical(self):
        # Real SO(2) hops, measured spin doublets from two different sites.
        rng = np.random.default_rng(8345)
        n = 4
        vol = 16
        r = 2
        c = op["spin_lift"](op["C"], vol, r)
        slots = [0, 2, 5, 7, 7*8+1, 7*8+3, 7*8+4, 7*8+6]
        plus = {0, 2}
        profiles = [np.array([.15, .35, .55, .75]), np.ones(n),
                    np.array([0., .3, .7, 1.]), np.zeros(n)]
        vectors = []
        for amp in (0., .09, .16, .25):
            theta = amp*rng.normal(size=(vol, 4))
            u = np.cos(theta)[..., None, None]*np.eye(2)
            u += np.sin(theta)[..., None, None]*np.array([[0., 1.], [-1., 0.]])
            d, _ = op["overlap"](u, (2, 2, 2, 2))
            p = pf(c @ d)
            self.assertGreater(p.real, 0.)
            v = kernel_list(d, c, slots)
            vectors.append(np.array(list(v.values())))
            for t in profiles:
                norm2, total = 0., 0j
                for mask, x in v.items():
                    norm2 += abs(x)**2*np.prod(t**np.array(powers(mask, n)))
                    item = mass(mask, x, plus, n)
                    if item is not None:
                        power, b = item
                        self.assertGreater(b.real, -1.e-12)
                        total += b*np.prod(t**np.array(power))
                m = np.zeros(len(d))
                m[slots] = np.repeat(t, 2)
                sq = np.sqrt(1-m)
                direct = pf(c @ (np.diag(m)+sq[:, None]*d*sq[None, :]))/p
                np.testing.assert_allclose(total, direct, atol=2.e-11)
                np.testing.assert_allclose(norm2, direct**2, atol=2.e-11)

        # Compare a mixture to a free vector in the same basis.
        e = np.array(vectors)
        weight = np.array([.6, .2, .13, .07])
        a = np.linalg.norm(e[0])
        b = weight @ np.linalg.norm(e, axis=1)
        err = b - np.vdot(e[0]/a, weight @ e).real
        self.assertGreater(err, 0.)
        lhs = weight @ np.linalg.norm(e-e[0], axis=1)
        self.assertLessEqual(lhs, (1+a)*sqrt(2*b*err))


if __name__ == "__main__":
    unittest.main()
