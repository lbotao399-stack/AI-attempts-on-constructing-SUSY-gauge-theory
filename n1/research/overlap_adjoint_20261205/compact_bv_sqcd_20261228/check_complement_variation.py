"""Complementary determinant. Full AP operator, resonant kernel and shell sums."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np


overlap = run_path(str(Path(__file__).with_name("overlap.py")))["overlap"]
shape = (2,)*4
coordinates = np.array(list(np.ndindex(*shape)))


def complement(angles):
    phases = np.exp(1j*angles)
    links = np.stack((phases.real, -phases.imag, phases.imag, phases.real), -1)
    D, _ = overlap(links.reshape(16, 4, 2, 2), shape)
    return np.eye(len(D))-D


def diagnostic(n, theta, replace=True):
    """Conditioned log(det) and squared single-site row norm for one character."""
    coords = np.ogrid[tuple(slice(n) for _ in range(4))]
    angles = [(2*np.pi*j+t)/n for j, t in zip(coords, theta)]
    b = sum(1-np.cos(p) for p in angles)-1
    sine = sum(np.sin(p)**2 for p in angles)
    w = np.sqrt(b*b+sine)
    # Stable both near a corner and near zero momentum.
    z = np.where(b > 0, sine/(2*w*(w+np.maximum(b, 0))), (w-b)/(2*w))
    if replace:
        for e in coordinates[1:]:
            z[tuple(n*e//2)] = 1/n**2
    return 2*np.log(z).sum(), 4*(1/z).mean()


class Variation(TestCase):
    def test_rows(self):
        angles = (np.zeros(4), np.arange(1, 5)/1000, np.array([2, -1, .4, .2]),
                  np.array([np.pi]*4))
        for t in angles:
            costs = []
            for n in (4, 8, 16, 32):
                ref = diagnostic(n, angles[-1], False)[0]
                logdet, row = diagnostic(n, t)
                self.assertLess(abs(ref)/n**4, 12)
                self.assertLess(row, 300)
                costs.append(logdet-ref)
            self.assertLess(abs(costs[-1]-costs[-2]), 3.)
            self.assertLess(max(np.abs(costs)), 40)

    def test_resonance(self):
        ref = complement(np.zeros((16, 4)))
        refdet = np.linalg.slogdet(ref)[1]
        # Both conjugate colors have periodic spin angles after the cancellation.
        flat = np.full((16, 4), np.pi/2)
        eig = np.linalg.svd(complement(flat), compute_uv=False)
        self.assertEqual(np.sum(eig < 1.e-12), 2*15*4)
        np.testing.assert_allclose(eig[:8], 1., atol=1.e-13)
        for t in (.5, .15, .05):
            logratio = np.linalg.slogdet(complement(flat+t/2))[1]-refdet
            expected = 2*(diagnostic(2, np.full(4, t), False)[0]
                          -diagnostic(2, np.full(4, np.pi), False)[0])
            self.assertAlmostEqual(logratio, expected, places=9)
        rng = np.random.default_rng(745)
        v = rng.normal(size=flat.shape)
        v -= v.mean(axis=0)
        for scale in (.01, .02):
            matrix = complement(flat+scale*v)
            logratio = np.linalg.slogdet(matrix)[1]-refdet
            self.assertLess(logratio, np.log(scale**2*(v*v).sum()))

    def test_zero_momentum_blocks(self):
        rng = np.random.default_rng(435)
        phases = np.broadcast_to(np.array([.1, .18, -.29, .19]), (16, 4))
        v = rng.normal(size=phases.shape)
        v -= v.mean(axis=0)
        matrix = complement(phases)
        step = 1.e-5
        tangent = (complement(phases+step*v)-complement(phases-step*v))/(2*step)
        f = np.exp(1j*np.pi*(coordinates @ (coordinates+.5).T))/4
        lift = np.kron(f, np.eye(8))
        fourier = lift.conj().T @ tangent @ lift
        diagonal = fourier.reshape(16, 8, 16, 8)
        self.assertLess(np.linalg.norm(np.einsum("papa->p", diagonal)), 3.e-9)
        self.assertLess(np.linalg.norm(np.einsum("papb->pab", diagonal)), 4.e-9)
        self.assertGreater(np.linalg.norm(tangent), 1.)
        # Compare the true quadratic term at two step sizes, with no linear fit.
        log0 = np.linalg.slogdet(matrix)[1]
        terms = []
        for s in (.002, .001, .0005):
            det = np.linalg.slogdet(complement(phases+s*v))
            self.assertLess(abs(det[0]-1), 1.e-11)
            terms.append(np.expm1(det[1]-log0)/s**2)
        self.assertGreater(abs(terms[-1]), 1.e-3)
        np.testing.assert_allclose(terms, terms[-1], atol=.001, rtol=.015)


if __name__ == "__main__":
    main()
