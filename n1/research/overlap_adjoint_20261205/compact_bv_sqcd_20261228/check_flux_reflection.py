"""Finite verification of the cut and vacuum-multiplier identities."""
from itertools import combinations, product
from math import gcd
import unittest

import numpy as np


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=2.e-12, atol=5.e-10)


def pf(b):
    return b[0]*b[5]-b[1]*b[4]+b[2]*b[3]


def oriented_entries(axis):
    pairs = list(combinations(range(4), 2))
    return ([i for i, pair in enumerate(pairs) if axis not in pair],
            [i for i, pair in enumerate(pairs) if axis in pair])


class TestFlux(unittest.TestCase):
    def test_finite_gram(self):
        # Choose a finite repeated-character representation and independent
        # half vectors. General entries need not be real or positive.
        rng = np.random.default_rng(3413)
        for n in (2, 3, 4):
            group = np.array(list(product(range(n), repeat=3)))
            p = rng.integers(n, size=(29, 3))
            V = rng.normal(size=(29, 8)) + 1j*rng.normal(size=(29, 8))
            phases = np.exp(2j*np.pi*(group@p.T)/n)
            gram = V.conj().T@(phases[:, :, None]*V)
            norm = np.real(np.diag(gram[0]))
            self.assertLess(np.max(abs(gram)**2-norm[:, None]*norm[None, :]), 1.e-8)
            chars = np.exp(-2j*np.pi*(group@group.T)/n)
            projected = (chars@gram.reshape(len(group), -1)).reshape(gram.shape)/len(group)
            for chi, block in zip(group, projected, strict=True):
                A = V[np.all(p == chi, axis=1)]
                close(block, A.conj().T@A)
            close(projected.sum(axis=0), gram[0])
            self.assertGreater(np.max(abs(gram[1:]-gram[0])), .01)

    def test_anomalous_multipliers(self):
        # A finite example, not a prediction of the number of vacua.
        for n in (2, 3, 4, 6):
            labels = np.arange(n)
            betas = np.array(list(product(range(n), repeat=6)))
            p = pf(betas.T) % n
            T = np.exp(-2j*np.pi*p[:, None]*labels/n)
            close(np.mean(T, axis=1), p == 0)
            close(np.roll(T, -1, axis=1), T*np.exp(-2j*np.pi*p[:, None]/n))
            close(T.sum(axis=0), [n**3*gcd(n, int(k))**3 for k in labels])
            for mu in range(4):
                magnetic, electric = oriented_entries(mu)
                reduced = betas.copy()
                reduced[:, electric] = 0
                self.assertFalse(np.any(pf(reduced.T)))
                # At fixed m, p is a linear combination of the three e's.
                # Recover coefficients by probing the three units.
                coeff = []
                for i in electric:
                    u = reduced.copy()
                    u[:, i] = 1
                    coeff.append(pf(u.T))
                close(np.sum(np.stack(coeff, axis=1)*betas[:, electric], axis=1) % n, p)
                # Reversal conjugates the corresponding multiplier.
                turned = betas.copy()
                turned[:, electric] *= -1
                close(np.exp(-2j*np.pi*(pf(turned.T) % n)[:, None]*labels/n), T.conj())
                self.assertEqual(len(magnetic), 3)
            # Temporal-character transforms at axis 0.
            m = np.array(list(product(range(n), repeat=3)))
            F = T.reshape(len(m), len(m), n)
            chars = np.exp(-2j*np.pi*(m@m.T)/n)
            blocks = np.einsum("ae,emk->amk", chars, F, optimize=True)/len(m)
            self.assertGreaterEqual(blocks.real.min(), -1.e-12)
            close(blocks.imag, 0)
            close(blocks.sum(axis=0), 1)
            pick = T[np.flatnonzero(p == 1)[0]]
            close(pick.mean(), 0)
            close((pick*np.exp(2j*np.pi*labels/n)).mean(), 1)
            print(n, "cyclic order,", len(betas), "fluxes,",
                  int(np.sum(p != 0)), "zero empty components")


if __name__ == "__main__":
    unittest.main()
