#!/usr/bin/env python3
"""Finite checks for overlap_energy_units_dec29.md.

Random paired models of the centered inverse on every rank stratum.  They test
the algebra used in Lemma 1 and equation (4).  They do not test the uniform
estimate (3), which is an input, or any limit.
"""
import hashlib
import itertools
import pathlib
import sys

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
NOTE = HERE / "overlap_energy_units_dec29.md"
TOL = 1e-9
count = 0


def ok(condition, message):
    global count
    count += 1
    if not condition:
        raise SystemExit(f"FAIL: {message}")


def blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def pins():
    """Every pinned local input in the note has the stated Git blob."""
    import re
    text = NOTE.read_text()
    found = re.findall(r"\]\(([^)#]+\.md)\)[^\n]*\n?\s*\*\*([0-9a-f]{40})\*\*", text)
    ok(len(found) >= 8, "pinned inputs not found")
    for name, digest in found:
        ok(blob((HERE / name).resolve()) == digest, f"pin {name}")
    return len(found)


def quaternionic(rng, rows, cols):
    """Complex 2r x 2c matrix with M = J conj(M) J^T, J = i sigma_2."""
    a = rng.normal(size=(rows, cols)) + 1j * rng.normal(size=(rows, cols))
    b = rng.normal(size=(rows, cols)) + 1j * rng.normal(size=(rows, cols))
    out = np.zeros((2 * rows, 2 * cols), complex)
    out[0::2, 0::2], out[0::2, 1::2] = a, b
    out[1::2, 0::2], out[1::2, 1::2] = -b.conj(), a.conj()
    return out


def unitary(rng, n):
    m = quaternionic(rng, n, n)
    w, v = np.linalg.eigh(m @ m.conj().T)
    return (v * w ** -0.5) @ v.conj().T @ m


def partner(row):
    """Partner of a row under the antiunitary spin pairing."""
    out = np.empty_like(row)
    out[0::2], out[1::2] = -row[1::2].conj(), row[0::2].conj()
    return out


def pfaffian(m):
    n = m.shape[0]
    if n == 0:
        return 1.0
    return sum((-1) ** (j - 1) * m[0, j]
               * pfaffian(np.delete(np.delete(m, (0, j), 0), (0, j), 1))
               for j in range(1, n))


class Model:
    """Plus and minus spaces of n quaternion lines, k of them in the kernel."""

    def __init__(self, rng, n, k, tie):
        self.n = n
        c = np.sort(rng.uniform(0.01, 0.97, n - k))
        if tie and n - k > 1:
            c[1] = c[0]
        self.c = np.concatenate([np.zeros(k), c])
        self.left, self.right = unitary(rng, n), unitary(rng, n)
        self.k = np.array([0.0 if x == 0 else np.sqrt(1 - x * x) / x
                           for x in self.c])
        self.heights = sorted(set(self.c[self.c > 0]))

    def mixed(self, select=lambda c: True):
        """The plus-minus block of E K C^{-1} on the selected heights."""
        d = np.repeat([k if c > 0 and select(c) else 0.0
                       for c, k in zip(self.c, self.k)], 2)
        return self.left.conj().T @ (d[:, None] * self.right)


def run(seed, trials):
    rng = np.random.default_rng(seed)
    worst = {"low": 0.0, "band": 0.0}
    detected = 0
    for trial in range(trials):
        n = int(rng.integers(1, 6))
        k = int(rng.integers(0, n)) if trial % 3 == 0 else 0
        m = Model(rng, n, k, trial % 2 == 0)
        full = m.mixed()
        f = rng.normal(size=2 * n) + 1j * rng.normal(size=2 * n)
        g = rng.normal(size=2 * n) + 1j * rng.normal(size=2 * n)

        # The signed complete pair (f, partner, e, partner) in the centered
        # word.  Like chiralities have no entry.  Its modulus is the square sum.
        total = 0.0
        for line in range(n):
            e = np.zeros(2 * n, complex)
            e[2 * line] = 1
            rows = [(0, f), (0, partner(f)), (1, e), (1, partner(e))]
            a = np.zeros((4, 4), complex)
            for i, j in itertools.combinations(range(4), 2):
                if rows[i][0] != rows[j][0]:
                    a[i, j] = rows[i][1] @ full @ rows[j][1]
                    a[j, i] = -a[i, j]
            value = -pfaffian(a)
            entry = abs(f @ full @ e) ** 2 + abs(f @ full @ partner(e)) ** 2
            ok(abs(value - entry) <= TOL * (1 + entry), "complete pair")
            ok(value.real >= -TOL, "positivity")
            total += value.real
        fk = np.linalg.norm(f @ full)
        ok(abs(total - fk ** 2) <= TOL * (1 + fk ** 2), "sum over lines")

        # Lemma 1: the absolute sum over whole height spaces up to u <= 1/2.
        kg = np.linalg.norm(full @ g)
        for u in (0.02, 0.1, 0.5):
            low = sum(abs(f @ m.mixed(lambda c, h=h: c == h) @ g)
                      for h in m.heights if h <= u)
            bound = 2 * u / np.sqrt(3) * fk * kg
            ok(low <= bound + TOL, "low tail")
            if bound > 0:
                worst["low"] = max(worst["low"], low / bound)
            # Without the factor u the estimate must fail for small heights.
            detected += low > (2 * u / np.sqrt(3)) ** 2 * fk * kg
        # The band up to 1 costs at most the two one-sided norms.
        band = sum(abs(f @ m.mixed(lambda c, h=h: c == h) @ g)
                   for h in m.heights)
        cap = min(fk * np.linalg.norm(g), np.linalg.norm(f) * kg)
        ok(band <= cap + TOL, "one-sided bound")
        if cap > 0:
            worst["band"] = max(worst["band"], band / cap)
    ok(detected > 0, "the test cannot see a wrong power of u")
    return worst


def main():
    pinned = pins()
    worst = run(20261229, 1500)
    print(f"PASS: {count} checks, {pinned} pinned inputs, "
          f"largest ratios low={worst['low']:.3f} band={worst['band']:.3f}")


if __name__ == "__main__":
    sys.exit(main())
