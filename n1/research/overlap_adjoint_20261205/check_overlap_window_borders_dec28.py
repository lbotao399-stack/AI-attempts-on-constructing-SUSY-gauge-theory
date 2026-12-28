"""Finite tests for Borders and Four, issue 305, adjoint overlap.

Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
The exact exterior computation uses the two pinned local programs below.
The numerical part checks projected inequalities in complex quaternionic
coordinates. No integration bound or cutoff limit is inferred.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import hashlib
import re
import runpy

import numpy as np

ROOT = Path(__file__).resolve().parent
stats = Counter()
coverage = Counter()
rng = np.random.default_rng(281222)


def test(tag, ok):
    if not ok:
        raise AssertionError((tag, stats))
    stats[tag] += 1


def blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def inputs():
    for tag in ("borders", "four"):
        path = ROOT / f"overlap_window_{tag}_dec28.md"
        refs = re.findall(r"\]\(([^)]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", path.read_text())
        test("notes", len(refs) >= 8)
        for name, expected in refs:
            test("input blob", blob(ROOT / name) == expected)
    path = ROOT / "check_overlap_window_border_dec25.py"
    words = ROOT / "check_overlap_occupied_words_dec24.py"
    test("words", blob(words) == "8ba8f1d3e7b93960e147d2a84dfd42fb059f96a6")
    test("border", blob(path) == "9deb543e8c530f018e03a5eb01219eac7b1e05c5")
    return runpy.run_path(str(path))


def exterior(lib, seed, k, m, size, repeat=False):
    p, mat, mul, inv, transpose, wedge, read, add, x, det = (
        lib[key] for key in "P mat mul inv transpose wedge read add X determinant".split())
    n = 6
    angles = [(3, 4, 5), (5, 12, 13), (7, 24, 25)]
    co, sn, pp = [], [], 1
    for j in range(n//2):
        a, b, c = angles[(j*seed) % 3] if j >= k else (0, 1, 1)
        co.append(a*inv(c) % p)
        sn.append(b*inv(c) % p)
        if j >= k:
            pp = pp*co[j]**2 % p
    ket = wedge(mat(n, 2*n, lambda i, j:
                    int(i == j % n)*(co if j < n else sn)[i//2]))
    test("vacuum", read(2*n, ket) == (0 if k else pp))
    cross = mat(n, n, lambda i, j: 0 if i < 2*k else
                sn[i//2]*inv(co[i//2])*lib["spin"](i, j))

    def rows(offset, count):
        return lib["frame"](n, offset + seed, lib["I"])[:2*count]

    f, e = rows(1, m), rows(4, m)
    u, v = rows(7, size), rows(10, size)
    if repeat:
        u[:2] = f[:2]
        if size > 1:
            v[2:4] = v[:2]

    def expand(z):
        left, right = f+u, e+v
        coeff = [1]*(2*m) + [w for w in z for _ in range(2)]
        main = mul(mul(left, cross), transpose(right))
        result = [[(entry*coeff[j] + int(i == j and i >= 2*m)) % p
                   for j, entry in enumerate(row)] + left[i][:2*k]
                  for i, row in enumerate(main)]
        result.extend([[row[t]*coeff[j] % p for j, row in enumerate(right)] +
                       [0]*(2*k) for t in range(2*k)])
        return pp*det(result) % p

    def direct(z, orientation):
        a, b = (0, n) if orientation == 1 else (n, 0)

        def insert(row, offset, vec):
            return add((value, x(2*n, offset+j, vec)) for j, value in enumerate(row) if value)

        val = ket
        # Literal product of centered slots, one coordinate at a time.
        for j in reversed(range(2*size)):
            extra = insert(u[j], a, insert(v[j], b, val))
            val = add(((1, val), (z[j//2], extra)))
        for group, off in ((e, b), (f, a)):
            for row in reversed(group):
                val = insert(row, off, val)
        return (-1)**m*read(2*n, val) % p

    # Separate all coefficients of degree at most two in each line weight.
    for z in product((-3, 0, 7), repeat=size):
        wanted = expand(z)
        for orient in (1, -1):
            actual = direct(z, orient)
            test("shifted exterior", wanted == actual)
            if k > m + size:
                test("insufficient slots", wanted == 0)
            if k and wanted:
                coverage["nonzero on zero vacuum"] += 1
            if k > m and wanted:
                coverage["extra lines required"] += 1
            if repeat:
                test("repeated auxiliary line", actual == direct((0,)+z[1:], orient))


def quaternion(a, b):
    ab = rng.normal(size=(2, a, b)) + 1j*rng.normal(size=(2, a, b))
    out = np.empty((2*a, 2*b), dtype=complex)
    out[::2, ::2], out[::2, 1::2] = ab
    out[1::2, ::2], out[1::2, 1::2] = -ab[1].conj(), ab[0].conj()
    return out/np.sqrt(4*b)


def real_det(x):
    v = np.linalg.det(x)
    test("positive determinant", v.real >= -1.e-8 and abs(v.imag) < 1.e-8*(1+abs(v)))
    return v.real


def norm2(x):
    return np.vdot(x, x).real


def le(tag, a, b):
    test(tag, a <= b + 1.e-8*(1+abs(b)))


def project(rank, repeat):
    # Treat the rows after all choices have been made on a draw.
    k = quaternion(7, 8)
    u, v = quaternion(rank, 7), quaternion(rank, 8)
    if repeat and rank > 1:
        u[-2:], v[:2] = u[:2], v[-2:]
    p, q = slice(0, 8), slice(2, 12)
    t, b = k[p, q], (u@k)[:, q]
    residual = np.eye(10) - np.linalg.pinv(b)@b
    le("rank tail", np.sum(np.linalg.svd(t, compute_uv=False)[2*rank:]**2),
       norm2(t@residual))
    for z in [rng.uniform(-.2, .2, rank), rng.uniform(-2, 2, rank), np.zeros(rank)]:
        end = v.T*np.repeat(z, 2)
        a, m = k[p, :]@end, np.eye(2*rank) + u@k@end
        scaled = np.repeat(np.exp(rng.uniform(-1, 1, rank)), 2)
        similar = scaled[:, None]*m/scaled[None, :]
        det = real_det(m)
        test("scalar similarity", np.isclose(real_det(similar), det))
        ind = np.arange(2*rank)
        if np.linalg.norm(similar - np.eye(len(ind)), 2) <= 1/(8*rank):
            le("threshold", .5, det)
        s = t - a@np.linalg.solve(m, b)
        total = 0.
        for i, j in product(range(4), range(5)):
            ii, jj = slice(2*i, 2*i+2), slice(2*j, 2*j+2)
            total += real_det(np.block([[t[ii, jj], a[ii]], [b[:, jj], m]]))
        test("Schur identity", np.isclose(2*total, det*norm2(s), atol=1.e-8))
        le("projected weighted bound", det*norm2(t@residual), 2*total)
    for i, j in product(range(rank), repeat=2):
        left, right = u[2*i:2*i+2], v[2*j:2*j+2]
        a, b0, m = k[p, :]@right.T, (left@k)[:, q], left@k@right.T
        total = 0.
        for x, y in product(range(4), range(5)):
            xx, yy = slice(2*x, 2*x+2), slice(2*y, 2*y+2)
            total += real_det(np.block([[t[xx, yy], a[xx]], [b0[:, yy], m]]))
        le("unshifted minor bound", real_det(m)*norm2(t@residual), 2*total)


def exponents():
    eps, factor = Fraction(1, 5), Fraction(29, 10)
    for a, b in product(range(1, 13), repeat=2):
        r, s = 12**a, 6*12**b
        # r, s are positive level indices, in negative log length.
        raw = 3*(r+s) - factor*abs(r-s) + Fraction(1, 10)*max(r, s)
        budget = 6*min(r, s) + eps*(r+s)
        test("measured powers", raw <= budget)
        decay = 6*(r+s-12**b) - 4*max(r, s) - budget
        test("union power", decay > 0)


if __name__ == "__main__":
    routines = inputs()
    for seed, ker, base, rank in product((1, 3), range(4), range(2), (1, 2)):
        exterior(routines, seed, ker, base, rank)
        if base:
            exterior(routines, seed, ker, base, rank, True)
    test("kernel exercised", coverage["extra lines required"] > 0)
    for _ in range(12):
        for rank in range(1, 5):
            project(rank, bool(_ % 2))
    exponents()
    print("Coverage", dict(coverage))
    for tag, count in sorted(stats.items()):
        print(tag, count)
    print("Passed", sum(stats.values()), "checks in", len(stats), "groups")
