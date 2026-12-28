"""Finite paired-block checks for the critical-height estimates.

OpenAI Codex GPT-6 /root, under Li Botao. Issue #305.
These examples use the exact finite block rules of Words and Saturation.
They do not sample the Wilson gauge law or check the limiting inequalities.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import hashlib
import math
import re

import numpy as np


HERE = Path(__file__).resolve().parent
J = np.array([[0, 1], [-1, 0]])
RNG = np.random.default_rng(280842)
CHECKED = Counter()
PINS = {
    "critical_compression_dec28.md": "6edc10382176e85ec733d771383ed4fd739c6afe",
    "critical_defect_dec28.md": "2f4ac0f231810610220c408b37a45c2804b0dd13",
    "critical_histogram_dec28.md": "4278d151ba30b0bfab5e7eb367d884664b5c2429",
    "critical_selection_dec28.md": "3946f1217d03a0267eff39ea9decce8ec69d3b7a",
    "critical_signed_dec28.md": "7336348d8b9a35695529a643f3b3550a970b9b70",
    "critical_gram_dec28.md": "e58bb32d7972ed6831fc812a894e91a902fc9d41",
    "critical_double_dec28.md": "9f69f076eff767997116b8c7486899def28d1e33",
    "critical_marginal_dec28.md": "d7eb52509b5e483be28836654873b8c486426248",
    "critical_compression_review_dec28.md": "42b587bec87b8061d3e3e7bd9785d67abe21abcf",
    "critical_double_review_dec28.md": "e809f8dd3570099dbd57a22a6129b87193975faf",
    "critical_marginal_review_dec28.md": "e1dead8079b10373ba5eb898524dd02b0ba5e8d6",
    "critical_selection_review_dec28.md": "23f1ab692110451e2d4513a9c9f96439cb1cee99"
}


def check(tag, x, y):
    if not (np.all(np.isfinite(x)) and np.all(np.isfinite(y))
            and np.allclose(x, y, atol=3e-9, rtol=5e-9)):
        raise AssertionError((tag, x, y))
    CHECKED[tag] += 1


def le(tag, x, y):
    if not (np.isfinite(x) and np.isfinite(y) and x <= y + 5e-9 * (1 + abs(y))):
        raise AssertionError((tag, x, y))
    CHECKED[tag] += 1


def verify_pins():
    def blob(name):
        data = (HERE / name).read_bytes()
        return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

    for name, want in PINS.items():
        check("notes and reviews", int(blob(name) == want), 1)
        if "_review_" in name:
            continue
        body = (HERE / name).read_text()
        refs = re.findall(r"^\* \[.+?\]\(([^)]+)\)\n  \*\*(\w{40})\*\*\.", body, re.M)
        check("reference inventory", len(refs), body.split("## 1.", 1)[0].count("* ["))
        le("nonempty references", 1, len(refs))
        for ref, sha in refs:
            check("donor blob", int(blob(ref) == sha), 1)


def subsets(n, k=None):
    for r in range(n + 1) if k is None else [k]:
        yield from combinations(range(n), r)


def parity(seq):
    return (-1) ** sum(x > y for i, x in enumerate(seq) for y in seq[i + 1:])


def paired(x):
    v = np.empty((2, len(x)), complex)
    v[0] = x
    v[1, ::2] = -x[1::2].conj()
    v[1, 1::2] = x[::2].conj()
    return v


def random_rows(row_signs, col_signs):
    signs = np.repeat(col_signs, 2)
    z = RNG.normal(size=(len(row_signs), 2, len(signs)))
    return np.vstack([paired((a + 1j * b) * (signs == s)) for s, (a, b)
                      in zip(row_signs, z)]) / np.sqrt(len(signs))


def rotate(signs):
    x = random_rows(signs, signs)
    w, v = np.linalg.eigh(x @ x.conj().T)
    return (v * (1 / np.sqrt(w))) @ v.conj().T @ x


def pair_ids(lines):
    return [i for j in lines for i in (2*j, 2*j+1)]


def norm(x):
    return np.linalg.norm(x)


def trace_coeff(ket, signs):
    return sum(math.prod(signs[j] for j in d) *
               ket[sum(3 << (2*j) for j in d)] for d in subsets(len(signs)))


def pfaffians(a):
    """Memoized Pfaffians of principal submatrices. Leading axes are batched."""
    @lru_cache(None)
    def pf(indices):
        if not indices:
            return np.ones(a.shape[:-2], complex)
        i, *rest = indices
        return sum((-1)**k * a[..., i, j] * pf(tuple(rest[:k] + rest[k+1:]))
                   for k, j in enumerate(rest))
    return pf


class Blocks:
    """Microscopic paired coordinates, with the kernel first."""

    def __init__(self, kernel, mixed, matches):
        self.k = 2*len(kernel)
        self.signs = list(kernel) + [1, -1]*len(mixed) + list(matches)
        self.n = 2*len(self.signs)
        self.p = math.prod(kernel) * math.prod(c*c for c in mixed)
        self.cinv = np.kron(np.diag(self.signs), J)
        heights = [0.0]*self.k + [c for c in mixed for _ in range(4)]
        self.heights = np.array(heights + [1.0]*(2*len(matches)))
        self.grid = sorted(set(self.heights))
        self.pos = [c for c in self.grid if c > 0]
        self.e = np.eye(self.n, dtype=complex)
        self.K = np.zeros((self.n, self.n))
        d = np.diag(self.heights**2)
        for i, c in enumerate(mixed):
            a = self.k + 4*i
            s = np.sqrt(1-c*c)
            sl = slice(a, a+4)
            self.K[sl, sl] = -s/c * np.kron(J, np.eye(2))
            d[sl, sl] += c*s * np.kron(J, np.eye(2))
        check("GW inverse on complement", d @ (self.K+self.e),
              np.diag(self.heights > 0))
        self.A = self.K @ self.cinv
        check("mixed skew", self.A.T, -self.A)

    def mask(self, rows, c):
        return rows * (self.heights == c)

    def form(self, bare=False, weights=None):
        cov = self.A + bare*self.cinv
        if weights is None:
            return cov
        return np.array([weights.get(c, 1) for c in self.heights])[:, None] * cov

    def ket(self, x, start=0, bare=False, weights=None):
        """Return all subwords on x, with the initial start rows compulsory."""
        k, n = self.k, x.shape[-2]
        y = x[..., :k]
        a = x @ self.form(bare, weights) @ x.swapaxes(-1, -2)
        z = np.zeros(x.shape[:-2] + (k, k), complex)
        aug = np.concatenate((np.concatenate((a, y), axis=-1),
                              np.concatenate((-y.swapaxes(-1, -2), z), axis=-1)),
                             axis=-2)
        pf = pfaffians(aug)
        val = np.zeros(x.shape[:-2] + (1 << (n-start),), complex)
        for subset in subsets(n-start):
            if start+len(subset) < k or (start+len(subset)) % 2:
                continue
            idx = tuple(range(start)) + tuple(start+i for i in subset) + tuple(range(n, n+k))
            val[..., sum(1 << i for i in subset)] = (-1)**(k//2)*self.p*pf(idx)
        return val

    def direct(self, x, bare=False, weights=None):
        """Independent compulsory determinant expansion for one ordered list."""
        n = len(x)
        pf = pfaffians(x @ self.form(bare, weights) @ x.T)
        total = 0j
        for slots in subsets(n, self.k):
            other = tuple(i for i in range(n) if i not in slots)
            det = np.linalg.det(x[list(slots), :self.k])
            total += parity(slots + other)*det*pf(other)
        return self.p*total


def lines_and_moments(b, x, signs):
    base = b.ket(x)
    lam = trace_coeff(base, signs)
    check("linear norm", lam, norm(base))
    lam = lam.real
    e_sum = 0.0
    for sig in (1, -1):
        lines = [i for i, s in enumerate(b.signs) if s == sig]
        ids = pair_ids(lines)
        pos = [j for j in ids if j >= b.k]
        arr = {}
        moments = []
        for j in range(len(lines) + 1):
            total = 0.0
            for sub in combinations(lines, j):
                slots = pair_ids(sub)
                y = b.ket(np.vstack((b.e[slots], x)), len(slots))
                p = sig**j * trace_coeff(y, signs)
                check("real trace", p.imag, 0)
                le("positive trace", 0, p.real)
                total += p.real
                if all(k >= b.k for k in slots):
                    if j not in arr:
                        arr[j] = 0
                    arr[j] += p.real
            moments.append(total)
        e_sum += moments[1]
        single = np.stack([b.ket(np.vstack((b.e[i], x)), 1) for i in ids])
        check("single square", norm(single)**2, 2*lam*moments[1])
        if not pos:
            continue
        gram = single[-len(pos):] @ single[-len(pos):].conj().T
        if lam > 1e-9:
            for t in (0.085, 0.94, 1.36):
                check("moment polynomial", lam**2 * np.linalg.det(
                    np.eye(len(gram)) + t * gram/lam**2), sum(v*t**j for j, v in arr.items())**2)
        for k in range(2, min(len(pos), 4) + 1):
            square_sum = 0
            for sub in combinations(range(len(pos)), k):
                u = b.e[[pos[i] for i in sub]]
                y = b.ket(np.vstack((u, x)), k)
                if lam > 1e-9:
                    check("Gram minor", norm(y)**2,
                          lam**2 * np.linalg.det(gram[np.ix_(sub, sub)]/lam**2))
                else:
                    check("deficient vanishing", norm(y), 0)
                square_sum += norm(y)**2
            check("all principal minors", square_sum,
                  sum(arr.get(i, 0)*arr.get(k-i, 0) for i in range(k+1)))
            le("middle bound", square_sum, (k+1)*moments[k//2]*moments[(k+1)//2])
        a, v = random_rows([sig, sig], b.signs)[::2]
        tv = sum(norm(b.ket(np.vstack((b.mask(a, c), b.mask(v, d), x)), 2))
                 for c, d in product(b.pos, repeat=2))
        le("double positive heights", tv, 2*norm(a)*norm(v)*moments[1])
    return lam, e_sum


def mixed_budget(b, x, signs, lam, e_sum):
    k = b.k
    h, tail = x[:k], x[k:]
    kappa = b.direct(h).real
    le("compulsory mass", kappa, lam)
    le("one complete moment", kappa*norm(tail @ b.K)**2, 2*e_sum)
    for sig in (1, -1):
        u = random_rows([sig], b.signs)
        tau = u[:, :k] @ np.linalg.inv(h[:, :k])
        g = u - tau @ h
        probe = sig * trace_coeff(b.ket(np.vstack((u, x)), 2), signs)
        check("defect imaginary part", probe.imag, 0)
        le("replacement", kappa*norm(tau[0])**2, probe.real)
        m = 0
        for i, s in enumerate(b.signs):
            e = b.e[2*i:2*i+2]
            p = s*sig*trace_coeff(b.ket(np.vstack((u, e, x)), 4), signs)
            le("positive mixed", 0, p.real)
            m += p.real
            if 2*i < k:
                continue
            lhs = s*sig*b.direct(np.vstack((u, e, h)))
            check("defect triangular", lhs,
                  kappa*norm(g[0] @ b.A @ e.T)**2)
            for j in range(k//2):
                drop = h[[a for a in range(k) if a//2 != j]]
                d2 = norm(tau[0, 2*j:2*j+2])**2
                for l, t in enumerate(signs[k//2:]):
                    v = tail[2*l:2*l+2]
                    rows = np.vstack((u, e, drop, v))
                    lhs = sig*s*signs[j]*t*b.direct(rows)
                    check("mixed replaced pair", lhs,
                          kappa*d2*norm(v[0] @ b.A @ e.T)**2)
        le("mixed cost", kappa*(norm(g[0] @ b.K)**2 +
                                norm(tau[0])**2*norm(tail @ b.K)**2/2), m)
    inverse = norm(tail @ b.K)**2
    us = {c: norm(b.mask(tail, c) @ b.A @ tail.T) for c in b.pos}
    le("free pair", sum(us.values()), np.sqrt(inverse)*norm(tail))
    for d in b.pos:
        if d <= 0.5:
            le("small pair", sum(v for c, v in us.items() if c <= d),
               2*d*inverse/np.sqrt(3))


def projected(b, x, signs, deficient):
    weights = {c: complex(*RNG.normal(size=2)) for c in b.pos}
    s = np.repeat(signs, 2)
    n = b.k + (4 if b.k == 0 or (b.k == 2 and len(x) == 8) else 2)
    # Include a full mixed pair in addition to any kernel-capable rows.
    kept = list(range(b.k))
    for sig in (1, -1):
        choices = [i for i in range(b.k, len(x)) if s[i] == sig]
        kept.extend(choices[:(n-b.k)//2])
    check("balanced list", len(kept), n)
    RNG.shuffle(kept)
    rows = x[kept]
    assignments = list(product(b.grid, repeat=n))
    masked = np.array([[b.mask(row, c) for row, c in zip(rows, a)] for a in assignments])
    for bare in (False, True):
        values = b.ket(masked, n, bare)[..., 0]
        total = b.direct(rows, bare)
        check("uncut restoration", values.sum(), total)
        check("direct expansion", b.ket(rows, n, bare)[0], total)
        if not bare and not deficient:
            le("active centered sample", 1e-6, abs(total))
            for c in b.pos:
                moved = []
                for i in range(n):
                    sub = rows.copy()
                    sub[i] = b.mask(rows[i], c)
                    moved.append(s[kept[i]]*b.direct(sub))
                check("signed movement", sum(moved), 0)
        hist = defaultdict(complex)
        for a, v in zip(assignments, values):
            odd = any(a.count(c) % 2 for c in b.pos)
            if a.count(0) != b.k or odd:
                check("compulsory and positive count", v, 0)
            hist[tuple(a.count(c)//2 for c in b.pos)] += v
            if not bare:
                for c in b.pos:
                    check("chiral count", v*sum(s[i] for i, d in zip(kept, a) if d == c), 0)
        if not bare and not deficient and n-b.k >= 4:
            le("active tied heights", 1e-6,
               max(abs(v) for k, v in hist.items() if max(k) >= 2))
        marked = sum(val*math.prod(weights[c]**e for c, e in zip(b.pos, multi))
                     for multi, val in hist.items())
        check("marked histogram", marked, b.direct(rows, bare, weights))
        check("kernel contact unchanged", marked,
              b.direct(rows, bare, {0: 0, **weights}))
        for i, j in combinations(range(n), 2):
            if s[kept[i]] != s[kept[j]]:
                continue
            for c, d in product(b.grid, repeat=2):
                ans = sum(v for a, v in zip(assignments, values) if (a[i], a[j]) == (c, d))
                sub = rows.copy()
                sub[i], sub[j] = b.mask(rows[i], c), b.mask(rows[j], d)
                check("ordered marginal", ans, b.direct(sub, bare))


def run():
    verify_pins()
    examples = [
        ([], [0.19, 0.63], [1, -1], [1, 1, -1, -1], False),
        ([], [0.3, 0.3], [], [1, 1, -1, -1], False),
        ([1], [0.29, 0.7], [], [1, 1, -1, -1], False),
        ([1], [0.12, 0.78], [-1], [1, 1, -1], False),
        ([-1], [0.2, 0.2], [1], [-1, 1, -1], False),
        ([1, -1], [0.28], [1, -1], [1, -1, 1, -1], False),
        ([1, 1], [0.23], [-1], [1, 1, 1, -1], False),
        ([-1, -1], [0.6], [1], [-1, -1, -1, 1], False),
        ([1, -1], [0.14, 0.68], [], [1, -1, 1, -1], True),
    ]
    for kernel, mixed, matching, signs, deficient in examples:
        b = Blocks(kernel, mixed, matching)
        x = random_rows(signs, b.signs)
        x[b.k:, :b.k] = 0
        if deficient:
            x[:, :2] = 0
        lam, e_sum = lines_and_moments(b, x, signs)
        if not deficient:
            mixed_budget(b, x, signs, lam, e_sum)
        y = rotate(signs) @ x
        after = lines_and_moments(b, y, signs)
        check("paired output rotation", (lam, e_sum), after)
        projected(b, y, signs, deficient)
    for name, n in sorted(CHECKED.items()):
        print(f"{name}  {n}")
    print(f"{len(examples)} examples, {sum(CHECKED.values())} checks")


if __name__ == "__main__":
    run()
