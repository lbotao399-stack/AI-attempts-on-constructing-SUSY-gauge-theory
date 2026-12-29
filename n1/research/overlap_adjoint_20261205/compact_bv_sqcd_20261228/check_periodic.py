"""Periodic zero modes in a principal triple. See simple_periodic.md."""
from collections import Counter
from math import prod
from pathlib import Path
from runpy import run_path
import unittest

import numpy as np
import scipy.linalg as la
import sympy as sp

ROOT = Path(__file__).resolve().parent
Simple = run_path(str(ROOT/"lie_data.py"))["Simple"]
ov = run_path(str(ROOT/"overlap.py"))
gamma, chi, pauli = (ov[k] for k in ("GAMMA", "CHI", "_pauli"))


def principal(key):
    group = Simple(key)
    n = group.rank
    c = group.cartan.inv()*(2*sp.ones(n, 1))
    if not all(x.is_Integer and x > 0 for x in c):
        raise ArithmeticError("bad principal coweight")
    height = Counter(sum(a) for a in group.positive_roots)
    height[0] = n
    mul = [height[j]-height[j+1] for j in range(max(height)+1)]
    if min(mul) < 0 or mul[0] or sum(mul) != n:
        raise ArithmeticError("bad principal multiplicities")
    result = tuple(j for j, count in enumerate(mul) for _ in range(count))
    if sum(2*j+1 for j in result) != group.dim:
        raise ArithmeticError("lost a color direction")
    return result


def spin(j):
    t = np.arange(-j, j+1)
    e = np.diag(np.sqrt((j-t[:-1])*(j+1+t[:-1])), -1)
    return (e+e.T)/2, (e-e.T)/(2j), np.diag(t)


def bare(shifts):
    """Positive spectral plane of the Wilson kernel, spin first."""
    d = shifts[0].shape[-1]
    h = 3*np.kron(chi, np.eye(d)).astype(complex)
    for g, u in zip(gamma, shifts):
        f = np.kron(chi@(np.eye(4)-g), u)
        h = h-(f+f.conj().swapaxes(-1, -2))/2
    eig, vec = np.linalg.eigh(h)
    if not (np.max(eig[..., :2*d]) < -0.4 and np.min(eig[..., 2*d:]) > 0.4):
        raise ArithmeticError("gap or rank failed")
    return vec[..., 2*d:]


def symbol(j, eps, points):
    links = [la.expm(-1j*eps*a) for a in spin(j)]+[np.eye(2*j+1)]
    return bare([np.exp(1j*p)[:, None, None]*u
                 for p, u in zip(points.T, links)])


def graph(occupied):
    d = occupied.shape[-1]
    return occupied[..., d:, :]@np.linalg.inv(occupied[..., :d, :])


def full_plane(links):
    n = round(len(links)**0.25)
    vol, d = len(links), links.shape[-1]
    shifts = []
    for mu in range(4):
        f = np.zeros((vol, d, vol, d), complex)
        for i, x in enumerate(np.ndindex((n,)*4)):
            x = list(x)
            x[mu] = (x[mu]+1) % n
            f[i, :, np.ravel_multi_index(x, (n,)*4), :] = links[i, mu]
        shifts.append(f.reshape(vol*d, vol*d))
    return bare(shifts)


class Chart(unittest.TestCase):
    def test_principal(self):
        expected = {
            "G2": (1, 5), "F4": (1, 5, 7, 11),
            "E6": (1, 4, 5, 7, 8, 11),
            "E7": (1, 5, 7, 9, 11, 13, 17),
            "E8": (1, 7, 11, 13, 17, 19, 23, 29),
        }
        for n in range(1, 11):
            expected[f"A{n}"] = tuple(range(1, n+1))
            if n >= 2:
                expected[f"B{n}"] = expected[f"C{n}"] = tuple(range(1, 2*n, 2))
            if n >= 4:
                expected[f"D{n}"] = tuple(sorted((*range(1, 2*n-2, 2), n-1)))
        for key, want in expected.items():
            self.assertEqual(principal(key), want)
        for j in {j for v in expected.values() for j in v}:
            block = sum(np.kron(p, x) for p, x in zip(pauli, spin(j)))
            spectrum = np.repeat([-j-1, j], [2*j, 2*j+2])
            np.testing.assert_allclose(np.linalg.eigvalsh(block), spectrum, atol=2.e-12)
            self.assertGreater(prod(map(int, spectrum)), 0)
        print(len(expected), "principal triples. E8 spins", principal("E8"))

    def test_zero_branch(self):
        for j in (1, 2, 5, 11, 29):
            eps = 1/128**2
            col = symbol(j, eps, np.zeros((1, 4)))[0]
            d = col.shape[-1]
            # The derivative is in the *off-diagonal projection*, before
            # taking a singular basis or any graph over plus.
            deriv = col[:d]@col[d:].conj().T/eps
            expect = -sum(np.kron(p, x) for p, x in zip(pauli, spin(j)))/2
            self.assertLess(np.linalg.norm(deriv-expect, 2), eps**2*(j+1)**3)
            self.assertGreater(np.min(np.linalg.svd(col[:d], compute_uv=False)),
                               0.49*j*eps)

    def test_nonzero_and_volume(self):
        for n in (4, 6, 8):
            p = np.array(list(np.ndindex((n,)*4)))
            p = np.where(p > n//2, p-n, p)*(2*np.pi/n)
            col = symbol(1, n**-2, p)
            z = col.shape[-1]
            sig = np.linalg.svd(col[:, :z], compute_uv=False)[:, -1]
            zero = np.isclose(p, 0).all(axis=1)
            self.assertEqual(int(zero.sum()), 1)
            self.assertGreater(np.min(sig[zero]), 0.49/n**2)
            self.assertGreater(np.min(sig[~zero]/np.linalg.norm(p[~zero], axis=1)),
                               0.13)
            x = graph(col)
            for ax in (1, 2):
                norms = (np.abs(x)**2).sum(axis=ax).mean(axis=0)**0.5
                self.assertLess(max(norms), 3)
            self.assertTrue(1.9 < 1/(sig[0]*n**2) < 2.1)

    def test_local_perturbation(self):
        # A full periodic lattice without a simultaneous Fourier basis.
        n = 2
        v = n**4
        t = ov["su_generators"](2)
        cols = []
        for eps in (0.25, 0.125, 0.0625):
            base = np.array([la.expm(eps*x) for x in t]+[np.eye(2)])
            links = np.tile(base, (v, 1, 1, 1))
            q = full_plane(ov["adjoint"](links, t))
            links[5, 2] = la.expm(eps**2*t[0])@links[5, 2]
            z = full_plane(ov["adjoint"](links, t))
            m = q.shape[-1]
            q0 = q@q.conj().T
            z0 = z@z.conj().T
            self.assertLess(np.linalg.norm(q0-z0, 2), eps**2)
            self.assertGreater(np.min(np.linalg.svd(z[:m], compute_uv=False)), eps/3)
            j = np.kron(np.eye(2), np.kron(1j*pauli[1], np.eye(m//2)))
            np.testing.assert_allclose(j@z0.conj(), z0@j, atol=5.e-14)
            # Mimic a bounded quaternionic stationary displacement.
            h = np.diag(np.repeat([1., 1., -1., -1.], m//2))
            c = eps**2*(np.eye(2*m)-z0)@h@z0
            np.testing.assert_allclose(c@c, 0, atol=5.e-16)
            changed = z+c@z
            # Phase comparisons are made on the same basis of the domain.
            before = np.linalg.slogdet(z[:m])
            after = np.linalg.slogdet(changed[:m])
            self.assertLess(abs(after[0]-before[0]), 1.e-11)
            self.assertGreater(after[1], m*np.log(eps/3))
            self.assertGreater(abs(after[1]-before[1]), 0.01*eps**2)
            x = graph(changed)
            np.testing.assert_allclose(x@changed[:m], changed[m:], atol=2.e-14)
            np.testing.assert_allclose(j[m:, m:]@x.conj(), x@j[:m, :m],
                                       atol=1.e-12)
            delta = graph(z)-graph(q)
            cost = max(np.linalg.norm(delta, axis=ax).max() for ax in (0, 1))
            cols.append(cost)
            self.assertLess(cost, 0.2)
        print("Local perturbation of a 2^4 periodic chart. Site costs",
              " ".join(f"{v:.7g}" for v in cols))


if __name__ == "__main__":
    unittest.main()
