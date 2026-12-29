"""Floating tests on complete finite matrices. No gauge average or limit test."""
from pathlib import Path
import os
import runpy
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np

op = runpy.run_path(str(Path(__file__).with_name("overlap.py")))
basis, realify, adjoint = (op[k] for k in ("su_generators", "realify", "adjoint"))
C, chir, spin = (op[k] for k in ("C", "CHI", "spin_lift"))
pf, overlap, sqcd = (op[k] for k in ("log_pfaffian", "overlap", "sqcd_matrix"))
V, SHAPE = 16, (2, 2, 2, 2)


def close(a, b, tol=2.e-10):
    np.testing.assert_allclose(a, b, atol=tol, rtol=tol)


def transform(gauge):
    """Site-dependent matrix lifted to full site-spin-color order."""
    n = gauge.shape[-1]
    return np.einsum("xy,ij,xab->xiayjb", np.eye(len(gauge)), np.eye(4), gauge).reshape(
        4*len(gauge)*n, -1)


def links_gauge(u, v):
    f = v.reshape(*SHAPE, *v.shape[-2:])
    dst = np.stack([np.roll(f, -1, axis=mu).reshape(v.shape) for mu in range(4)], axis=1)
    return v[:, None] @ u @ dst.conj().swapaxes(-1, -2)


def random_su(n, seed, scale, size):
    rng = np.random.default_rng(seed)
    h = rng.normal(size=(*size, n*n-1)) @ basis(n).reshape(n*n-1, n*n)
    vals, w = np.linalg.eigh(1j * h.reshape(*size, n, n))
    return (w * np.exp(-1j * scale * vals)[..., None, :]) @ w.conj().swapaxes(-1, -2)


def pf_recursive(a):
    """Definition by first-slot expansion for an independent small oracle."""
    if not len(a):
        return 1
    indices = np.arange(len(a))
    ans = 0j
    for j in range(1, len(a)):
        pick = indices[(indices != 0) & (indices != j)]
        ans += (-1)**(j+1) * a[0, j] * pf_recursive(a[np.ix_(pick, pick)])
    return ans


class MatrixTests(unittest.TestCase):
    def test_orientation_saturation(self):
        rng = np.random.default_rng(77)
        for n in (0, 2, 4, 6, 8, 10):
            a = rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n))
            a -= a.T.copy()
            expected = pf_recursive(a)
            for panel in (1, 2, 3, 24):
                phase, size = pf(a, panel)
                close(phase * np.exp(size), expected)
        a = np.zeros((6, 6))
        a[:4, :4] = C
        self.assertEqual(pf(a), (0j, -np.inf))
        f = np.eye(6)[4:]
        close(op["source_pfaffian"](a, f), (-1, 0))
        close(op["source_pfaffian"](a, f[::-1]), (1, 0))
        self.assertEqual(op["source_pfaffian"](a, f[:1]), (0j, -np.inf))
        self.assertEqual(op["source_pfaffian"](a, np.tile(f[:1], (2, 1)))[0], 0j)

    def test_gauge_covariance_and_chiral_columns(self):
        n = 2
        t = basis(n)
        # A curved field far inside the simultaneous plaquette caps.
        u = random_su(n, 4, 1.e-5, (V, 4))
        v = random_su(n, 18, 0.8, (V,))
        ug = links_gauge(u, v)
        rg, rw = adjoint(v, t), realify(v)
        a, b = transform(rg), transform(rw)
        dg, gap = overlap(adjoint(u, t), SHAPE)
        dw, _ = overlap(realify(u), SHAPE)
        close(overlap(adjoint(ug, t), SHAPE)[0], a @ dg @ a.T)
        close(overlap(realify(ug), SHAPE)[0], b @ dw @ b.T)
        self.assertGreater(gap, 0.71)
        rng = np.random.default_rng(13)
        x = rng.normal(size=(V, 4)) + 1j*rng.normal(size=(V, 4))
        xg = np.einsum("xij,xj->xi", rw, x)
        y, generators = 0.3 - 0.07j, realify(t)
        close(op["kinetic"](realify(ug), SHAPE, xg), op["kinetic"](realify(u), SHAPE, x))
        mu = op["moment"](x, generators)
        close(op["moment"](xg, generators), np.einsum("xij,xj->xi", rg, mu))
        close(mu, op["moment"](x.conj(), generators)*(-1))
        close(op["moment"](x.real, generators), 0)
        mat = sqcd(dg, dw, x, generators, y)
        close(mat + mat.T, 0)
        gg = np.zeros_like(mat)
        start = 0
        for block in (a, a, b, b):
            sl = slice(start, start+len(block))
            gg[sl, sl] = block
            start += len(block)
        mat_g = sqcd(a @ dg @ a.T, b @ dw @ b.T, xg, generators, y)
        close(mat_g, gg @ mat @ gg.T)
        close(pf(mat_g), pf(mat))
        close(pf(mat), pf(sqcd(dg, dw, x, generators, y, summed=True)))

        # Full (eta, X) generator, and the independently varied scalar row.
        gen = np.zeros_like(mat)
        charge = -0.6
        idx = 0.
        for start, dr, q in ((0, dg, 1), (2*len(dg), dw, charge-1)):
            size = len(dr)
            r = size // (4*V)
            g = spin(chir, V, r)
            close(g @ dr + dr @ g, 2*dr @ g @ dr)
            close((spin(C, V, r) @ dr).T, -spin(C, V, r) @ dr)
            ident = np.eye(size)
            gen[start:start+2*size, start:start+2*size] = 1j*q*np.block(
                [[g @ (ident-dr), g], [g @ dr, np.zeros_like(g)]])
            idx += q * np.trace(g @ (ident-dr))
        close(np.trace(gen), 1j*idx)
        delta = (sqcd(dg, dw, 1j*charge*x, generators, y)
                 - sqcd(dg, dw, np.zeros_like(x), generators, y))
        close(gen.T @ mat + mat @ gen + delta, 0)
        self.assertGreater(np.linalg.norm(gen.T @ mat + mat @ gen), 1.)
        # Constant superpotential Hessian and the Schur identity, including mu = 1.
        for m in (0., 0.4, 2., 2.6):
            h = np.tile(np.eye(4)*m, (V, 1, 1))
            free = sqcd(dg, dw, x, generators, 0., hessian=h)
            dmass = (1-m/2)*dw + (m/2)*np.eye(len(dw))
            pg, lg = pf(spin(C, V, 3) @ dg)
            pw, lw = pf(spin(C, V, 4) @ dmass)
            close(pf(free), (pg * pw, lg+lw))
            close(pg * pw, 1.)

    def test_higgs_limit(self):
        # A nontrivial SU(2) residual holonomy inside SU(3). At n=2, H is trivial.
        for n in (2, 3):
            t = basis(n)
            d, k, r = len(t), 2*n-1, 2*n
            v = np.eye(r)[n-1]
            u = np.tile(np.eye(n, dtype=complex), (V, 4, 1, 1))
            if n == 3:
                angles = np.array([0.23, -0.17, 0.31, 0.11])
                u[:, :, 0, 0] = np.exp(1j*angles)
                u[:, :, 1, 1] = np.exp(-1j*angles)
            gens = realify(t)
            gv = gens @ v
            broken = np.linalg.norm(gv, axis=1) > 0.1
            self.assertEqual(int(sum(broken)), k)
            tangents = np.arange(r) != n-1
            dg = overlap(adjoint(u, t), SHAPE)[0]
            dw = overlap(realify(u), SHAPE)[0]
            y = (0.41+0.13j)
            # Leading coefficient for phi_x=s v, so R=s sqrt(V).
            expected = 4*V * (k*np.log(abs(y)) + np.linalg.slogdet(
                gv[broken][:, tangents])[1])
            for dr, mask, dual in ((dg, ~broken, False), (dg, broken, True),
                                    (dw, tangents, True), (dw, ~tangents, False)):
                if not mask.any():
                    continue
                take = np.tile(mask, 4*V)
                sub = dr[np.ix_(take, take)]
                if dual:
                    sub = np.eye(len(sub))-sub
                ph, l = pf(spin(C, V, int(sum(mask))) @ sub)
                close(ph, 1.)
                expected += l
            errors = []
            for s in (100., 1000., 100000.):
                x = s*np.exp(0.37j)*np.tile(v, (V, 1))
                mat = sqcd(dg, dw, x, gens, y, summed=True)
                # Numerically condition the same congruence used in the proof.
                mask = np.zeros(len(mat), dtype=bool)
                mask[len(dg):2*len(dg)] = np.tile(broken, 4*V)
                mat[mask, :] /= s
                mat[:, mask] /= s
                ph, logabs = pf(mat)
                err = abs(ph*np.exp(logabs-expected)-1)
                errors.append(err)
            self.assertGreater(errors[0], errors[1])
            self.assertLess(errors[-1], 5.e-6)
            print(f"SU({n}) {len(mat)} coordinates, relative errors "
                  + ", ".join(f"{v:.3g}" for v in errors), flush=True)


if __name__ == "__main__":
    unittest.main(verbosity=2)
