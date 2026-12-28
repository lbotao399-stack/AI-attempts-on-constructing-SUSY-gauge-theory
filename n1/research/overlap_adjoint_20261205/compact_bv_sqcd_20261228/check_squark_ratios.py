"""Quadrature and sampler cross-checks for squark_ratios.md."""
from itertools import combinations
from math import exp, lgamma, log, pi
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.special import betaln, roots_legendre

impl = run_path(str(Path(__file__).with_name("squark_spectra.py")))
Model, LogRatios, sample = (impl[name] for name in ("Model", "LogRatios", "sample"))


def observables(y, z, special):
    frac = y/y.sum(axis=1, keepdims=True)
    obs = [frac[:, 0], frac[:, -1], (frac**2).sum(axis=1)]
    if special:
        obs.extend((z*z, z*frac[:, 0], z*z*frac[:, 0]**2))
    return np.array(obs)


def quadrature(m, order):
    """Integrate raw Gram density (1) at s_c=1, using actual masses for M."""
    t, w = roots_legendre(order)
    axes = [(t+1)/2]*(m.c-1)+[t]*m.special
    weights = [w/2]*(m.c-1)+[w]*m.special
    if not axes:
        p = np.empty((1, 0))
        total = np.ones(1)
    else:
        p = np.stack(np.meshgrid(*axes, indexing="ij"), axis=-1).reshape(-1, len(axes))
        total = np.prod(np.meshgrid(*weights, indexing="ij"), axis=0).ravel()
    y = np.ones((len(p), m.c))
    for i in reversed(range(m.c-1)):
        y[:, i] = y[:, i+1]*p[:, i]
        total *= y[:, i+1]
    for i, j in combinations(range(m.c), 2):
        total *= (y[:, j]-y[:, i])**m.beta
    z = p[:, -1] if m.special else np.zeros(len(p))
    if m.special:
        b = z*y[:, 0]
        total *= y[:, 0]*np.prod((y*y-b[:, None]**2)**(m.f-m.c), axis=1)
    else:
        total *= np.prod(y**m.a, axis=1)
    masses = m.masses(y)
    constant = m.log_volume
    if m.critical:
        total /= np.prod(masses, axis=1)**2
        constant += log(2)
    else:
        shape = (m.n-m.d)/3
        total *= (np.sum(masses**3, axis=1)/(16*pi*pi))**(-shape)
        constant += lgamma(shape)-log(3)
    return log(total.sum())+constant, observables(y, z, m.special)@total/total.sum()


def check_centered(test, values):
    n = values.shape[-1]
    test.assertTrue(np.isfinite(values).all())
    test.assertTrue(np.all(abs(values.mean(axis=-1))
                            <= 6*values.std(axis=-1)/np.sqrt(n)+2.e-11))


class Checks(TestCase):
    def test_concavity(self):
        rng = np.random.default_rng(8731)
        cases = (("SU", 2, 3), ("SU", 3, 4), ("SO", 3, 3), ("O", 5, 6),
                 ("U", 1, 2), ("USp", 1, 6), ("U", 4, 6), ("SU", 4, 7),
                 ("SO", 6, 8), ("USp", 4, 14), ("SU", 8, 13))
        for kind, c, f in cases:
            r = LogRatios(Model(kind, c, f))
            vec = rng.uniform(.05, 2.1, (60, r.dim))
            v, value, grad = r.tangent
            self.assertTrue((r.rates-grad > 0).all())
            self.assertTrue((r.remainder(vec) <= value+(vec-v)@grad+2.e-11).all())
            for fn in [r.remainder, r.log_density]:
                a, g = fn(vec, True)
                np.testing.assert_allclose(a, fn(vec))
                for i in range(r.dim):
                    z = np.zeros(r.dim)
                    z[i] = 2.e-6
                    est = (fn(vec+z)-fn(vec-z))/(2*z[i])
                    np.testing.assert_allclose(g[:, i], est, atol=2.e-7, rtol=6.e-8)
                p, q = vec[::2], vec[1::2]
                self.assertTrue((fn(.3*p+.7*q) >= .3*fn(p)+.7*fn(q)-1.e-11).all())

    def test_normalizers_and_shapes(self):
        rng = np.random.default_rng(92645)
        for args in [("SU", 2, 3), ("SU", 3, 4), ("SU", 3, 5), ("SO", 3, 3),
                     ("O", 3, 4), ("U", 2, 3), ("U", 2, 4), ("USp", 2, 8),
                     ("U", 1, 2), ("USp", 1, 6)]:
            m = Model(*args)
            r = LogRatios(m)
            log_j, avg = quadrature(m, 32)
            log_j2, avg2 = quadrature(m, 24)
            np.testing.assert_allclose(log_j, log_j2, rtol=0, atol=3.e-10)
            np.testing.assert_allclose(avg, avg2, rtol=0, atol=3.e-10)
            predicted = exp(log_j-r.log_envelope())
            self.assertGreater(predicted, 0)
            self.assertLessEqual(predicted, 1+1.e-12)
            y, z, lp = r.proposal(20000, rng)
            accept = np.exp(lp)
            self.assertLessEqual(accept.max(), 1+1.e-12)
            check_centered(self, accept-predicted)
            check_centered(self, (observables(y, z, m.special)-avg[:, None])*accept)
            y, z, lp = m.direct(50000, rng)
            self.assertLessEqual(lp.max(), 1.e-12)
            check_centered(self, (observables(y, z, m.special)-avg[:, None])*np.exp(lp))
            if m.critical:
                envelope = m.log_volume+log(2)-2*m.log_cm
                envelope += sum(betaln(m.power(i)-2*m.lie_dim(i), 1+m.beta)
                                for i in range(1, m.c))
                if m.special:
                    envelope += betaln(.5, m.f-m.c+1)
                check_centered(self, np.exp(lp)-exp(log_j-envelope))
                print(*args, f"direct (quadrature) {exp(log_j-envelope):.6f}")
            print(*args, f"log volume {log_j:.9f} tilt {predicted:.6f}",
                  f"direct (MC) {np.exp(lp).mean():.6f}")

    def test_samples(self):
        rng = np.random.default_rng(1609)
        for args in (("U", 1, 2), ("SU", 2, 3), ("USp", 2, 8), ("SO", 3, 3),
                     ("U", 2, 3), ("SU", 3, 4), ("SO", 2, 4)):
            m = Model(*args)
            _, avg = quadrature(m, 28)
            for method in ("tilt", "direct"):
                s, b, p = sample(m, 2200, rng, method)
                self.assertTrue(0 < p <= 1)
                self.assertTrue((np.diff(s, axis=1) > 0).all())
                self.assertTrue((s[:, 0] > abs(b)).all())
                check_centered(self, observables(s, b/s[:, 0], m.special)-avg[:, None])
                if m.critical:
                    np.testing.assert_allclose(m.kappa*s.sum(axis=1), 1.)
                else:
                    shape = (m.n-m.d)/3
                    T = m.T(s)
                    check_centered(self, T-shape)
                    check_centered(self, (T-shape)**2-shape)

    def test_bad_inputs(self):
        m = Model("SU", 3, 4)
        rng = np.random.default_rng(33)
        with self.assertRaises(ValueError):
            sample(m, 0, rng)
        with self.assertRaises(ValueError):
            sample(m, 8, rng, "wrong")
        with self.assertRaises(ValueError):
            sample(m, 8, rng, max_trials=3)
        with self.assertRaises(ValueError):
            LogRatios(m).remainder(np.zeros(3))
        with self.assertRaises(RuntimeError):
            sample(m, 100, rng, max_trials=100)


if __name__ == "__main__":
    main()
