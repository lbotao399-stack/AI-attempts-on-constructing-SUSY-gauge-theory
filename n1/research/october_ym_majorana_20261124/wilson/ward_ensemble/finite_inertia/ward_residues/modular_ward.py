"""Exact finite-field Green functions and physical clover contractions at rational link fields."""

from itertools import combinations
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from ward_sample import GAMMA, BIVECTOR, PROJECTORS
from wilson_gauge import geometry


class WilsonField:
    def __init__(self, prime, side, mass):
        self.p = p = prime
        self.n = side
        self.mass = mass
        self.coords, self.forward, self.backward = geometry(side)
        self.v = len(self.coords)
        self.inv2 = pow(2, -1, p)
        # Find a primitive 2N-th root. The thermal and periodic Fourier grids
        # use its odd and even powers respectively. The imaginary unit used
        # in the gamma matrices need not coincide with this root.
        order = 2 * side
        self.root = next(
            a
            for a in range(2, p)
            if pow(a, order, p) == 1
            and all(pow(a, d, p) != 1 for d in range(1, order) if order % d == 0)
        )
        self.I = next(a for a in range(2, p) if a * a % p == p - 1)

        def gaussian(a):
            return (a.real.astype(np.int64) + self.I * a.imag.astype(np.int64)) % p

        self.gamma = gaussian(GAMMA)
        self.bivector = gaussian(BIVECTOR)
        self.projectors = gaussian(2 * PROJECTORS) * self.inv2 % p
        self.free = self.free_kernel()

    def inv(self, x):
        return pow(int(x) % self.p, -1, self.p)

    def chart(self, t):
        t = np.asarray(t, dtype=np.int64) % self.p
        t2 = int(t @ t) % self.p
        return np.r_[1 - t2, 2 * t] * self.inv(1 + t2) % self.p

    def rot(self, q):
        p = self.p
        w, x, y, z = q
        v = q[1:]
        return (
            (2 * w * w - 1) * np.eye(3, dtype=np.int64)
            + 2 * np.outer(v, v)
            + 2 * w * np.array([[0, -z, y], [z, 0, -x], [-y, x, 0]])
        ) % p

    def free_kernel(self):
        p = self.p
        n = self.n
        mom = self.coords
        table = np.array([pow(self.root, j, p) for j in range(2 * n)], dtype=np.int64)
        powers = 2 * mom.copy()
        powers[:, 0] += 1
        waves = table[(self.coords @ powers.T) % (2 * n)]
        lam = table[powers % (2 * n)]
        rev = table[(-powers) % (2 * n)]
        real = (self.mass + 4 - (lam + rev).sum(axis=1) * self.inv2) % p
        odd = (lam - rev) * self.inv2 % p
        denom = (real**2 - (odd**2).sum(axis=1)) % p
        if np.any(denom == 0):
            raise ArithmeticError("Prime divides the free determinant")
        symbol = (
            real[:, None, None] * np.eye(4, dtype=np.int64)
            - np.einsum("vk,kij->vij", odd, self.gamma)
        ) % p
        symbol = symbol * np.array([self.inv(d) for d in denom])[:, None, None] % p
        return (waves @ symbol.reshape(-1, 16) % p * self.inv(self.v) % p).reshape(
            (n,) * 4 + (4, 4)
        )

    def kernel(self, rows, cols):
        rows = np.asarray(rows)
        cols = np.asarray(cols)
        delta = self.coords[rows, None, :] - self.coords[cols][None, :, :]
        sign = np.where(delta[:, :, 0] < 0, -1, 1)
        spin = self.free[tuple(np.moveaxis(delta % self.n, -1, 0))]
        eye = np.eye(3, dtype=np.int64)
        return (
            np.einsum("xy,xyij,ab->xiayjb", sign, spin, eye).reshape(
                len(rows) * 12, len(cols) * 12
            )
            % self.p
        )

    def links(self, defects):
        u = np.zeros((self.v, 4, 4), dtype=np.int64)
        u[:, :, 0] = 1
        for key, value in defects.items():
            u[key] = value
        assert np.all((u * u).sum(axis=-1) % self.p == 1)
        return u

    def product(self, x, y):
        w = x[:, 0] * y[:, 0] - np.sum(x[:, 1:] * y[:, 1:], axis=1)
        v = x[:, :1] * y[:, 1:] + y[:, :1] * x[:, 1:] + np.cross(x[:, 1:], y[:, 1:])
        return np.c_[w, v] % self.p

    def clovers(self, u):
        fields = []
        v = self.v
        p = self.p
        inv = np.array([1, -1, -1, -1])
        base = np.arange(v)
        for mu, nu in combinations(range(4), 2):
            word = [(mu, 1), (nu, 1), (mu, -1), (nu, -1)]
            field = np.zeros((v, 3), dtype=np.int64)
            for start in range(4):
                x = base
                q = np.zeros((v, 4), dtype=np.int64)
                q[:, 0] = 1
                for axis, sgn in word[start:] + word[:start]:
                    if sgn == 1:
                        q = self.product(q, u[x, axis])
                        x = self.forward[x, axis]
                    else:
                        x = self.backward[x, axis]
                        q = self.product(q, u[x, axis] * inv)
                field += q[:, 1:]
            fields.append(field * self.inv2 % p)
        return np.stack(fields, axis=1)

    def update(self, defects, sites):
        n = len(sites)
        out = np.zeros((n * 12, n * 12), dtype=np.int64)
        p = self.p
        idx = {x: i for i, x in enumerate(sites)}
        for (x, mu), q in defects.items():
            y = self.forward[x, mu]
            i, j = idx[x] * 12, idx[y] * 12
            sign = -1 if mu == 0 and self.coords[x, 0] == self.n - 1 else 1
            difference = self.rot(q) - np.eye(3, dtype=np.int64)
            out[i : i + 12, j : j + 12] -= sign * np.kron(
                self.projectors[2 * mu], difference
            )
            out[j : j + 12, i : i + 12] -= sign * np.kron(
                self.projectors[2 * mu + 1], difference.T
            )
        return out % p

    def eliminate(self, a, b):
        p = self.p
        n = len(a)
        work = np.concatenate((a, b), axis=1) % p
        det = 1
        for j in range(n):
            candidates = np.flatnonzero(work[j:, j])
            if not len(candidates):
                return 0, None
            i = j + int(candidates[0])
            if i != j:
                work[[i, j]] = work[[j, i]]
                det = -det
            pivot = int(work[j, j])
            det = det * pivot % p
            work[j, j:] = work[j, j:] * self.inv(pivot) % p
            work[j + 1 :, j:] = (
                work[j + 1 :, j:] - work[j + 1 :, j, None] * work[j, j:]
            ) % p
        for j in range(n - 1, -1, -1):
            work[:j, n:] = (work[:j, n:] - work[:j, j, None] * work[j, n:]) % p
        return det, work[:, n:]

    def columns(self, defects, origins, sinks):
        sites = np.unique([i for x, mu in defects for i in (x, self.forward[x, mu])])
        p = self.p
        delta = self.update(defects, sites)
        pivot = (
            np.eye(len(delta), dtype=np.int64) + self.kernel(sites, sites) @ delta
        ) % p
        det, local = self.eliminate(pivot, self.kernel(sites, origins))
        if det == 0:
            return 0, None
        result = (
            self.kernel(sinks, origins)
            - self.kernel(sinks, sites) @ (delta @ local % p)
        ) % p
        return det, result

    def check_columns(self, defects, origins, columns):
        data = columns.reshape(self.v, 4, 3, -1)
        p = self.p
        out = (4 + self.mass) * data
        rotations = np.tile(np.eye(3, dtype=np.int64), (self.v, 4, 1, 1))
        for key, q in defects.items():
            rotations[key] = self.rot(q)
        for mu in range(4):
            r = rotations[:, mu].copy()
            if mu == 0:
                r[self.coords[:, 0] == self.n - 1] *= -1
            for nei, col, pr in (
                (self.forward[:, mu], r, self.projectors[2 * mu]),
                (
                    self.backward[:, mu],
                    r[self.backward[:, mu]].transpose(0, 2, 1),
                    self.projectors[2 * mu + 1],
                ),
            ):
                rotated = np.einsum("xij,xsjb->xsib", col, data[nei]) % p
                out -= np.einsum("st,xtib->xsib", pr, rotated) % p
        out = out.reshape(self.v * 12, -1) % p
        for k, x in enumerate(origins):
            out[12 * x : 12 * x + 12, 12 * k : 12 * k + 12] -= np.eye(
                12, dtype=np.int64
            )
        if np.any(out % p):
            raise ArithmeticError("Direct global Wilson-column residual")

    def measure(self, defects, origins, check=False):
        p = self.p
        field = self.clovers(self.links(defects))
        sinks = (
            np.arange(self.v) if check else np.flatnonzero(np.any(field, axis=(1, 2)))
        )
        det, cols = self.columns(defects, origins, sinks)
        if not det:
            return 0, None
        if check:
            self.check_columns(defects, origins, cols)
        f = field[sinks]
        dates = self.coords[sinks, 0]
        t = self.n // 3
        chi = np.einsum("xpi,pab->xaib", f, self.bivector) % p
        tau = np.einsum("xpi,pab->xaib", f[:, :3], self.gamma[1:]) % p
        sup = np.einsum("xaib,bc->xaic", chi, self.gamma[0]) % p
        channels = np.zeros((3, 3, 2), dtype=np.int64)
        for i, origin in enumerate(origins):
            e = np.einsum("pi,pab->iab", field[origin, :3], self.bivector[:3]) % p
            b = np.einsum("pi,pab->iab", field[origin, 3:], self.bivector[3:]) % p
            prop = cols[:, 12 * i : 12 * (i + 1)].reshape(len(sinks), 4, 3, 4, 3)
            for k, r in enumerate((chi, tau, sup)):
                for time, w in (
                    [(t, 1)] if k == 0 else [(t + 1, self.inv2), (t - 1, -self.inv2)]
                ):
                    select = dates == time
                    at = np.einsum("xaib,xbidj->adj", r[select], prop[select]) % p
                    for j, src in enumerate((e, b, (e + b) % p)):
                        corr = -np.einsum("adj,jdb->ab", at, src) % p
                        channels[j, k] += w * np.array(
                            [np.trace(corr), np.trace(self.gamma[0] @ corr)]
                        )
        return det, channels * self.inv(len(origins)) % p
