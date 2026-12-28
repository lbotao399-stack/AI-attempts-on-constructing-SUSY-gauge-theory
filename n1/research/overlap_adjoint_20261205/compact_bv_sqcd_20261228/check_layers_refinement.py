"""Ordered entries, step derivative and uniform normalization correction."""
from functools import cache
from itertools import combinations, product
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

root = Path(__file__).resolve().parent
row = run_path(str(root/"check_layers_positive.py"))
hot = run_path(str(root/"check_heat_transfer.py"))
slab = hot["slab"]
lay, check = row["lay"], row["check"]
pf, G, C, J, close = (check[k] for k in ("pf", "G", "C", "J", "close"))
rng = np.random.default_rng(2137)


def pressure(n, u, m):
    # Coupled neutral Gaussian examples as in check_heat_positive.py.
    steps = np.full(m, u/(2*m))
    links = np.ones((n, 4, 1, 1))
    H = slab["ops"]["hermitian_wilson"](links, (1, 1, 1, n), (0, 1, 2))
    f = lay["ratio"](H, np.kron(np.eye(n), G), steps)
    M, y, t = .27+.16j, -.63+.17j, 1.92
    Z, g, w, B = slab["blocks"](n, u, t, np.eye(1))
    exact = slab["chiral"](n, u, t, M, y, 1, np.eye(1))
    moment = slab["moments"](B)
    D = f.D[::2, ::2]
    g = np.linalg.inv(D)-np.eye(2*n)
    A = np.eye(2*n)+g*np.tile([M, M.conjugate()], n)
    g = np.linalg.solve(A, g)
    v = 0j
    for k in range(n+1):
        terms = list(combinations(range(n), k))
        for I, L in product(terms, repeat=2):
            b = [2*i for i in I]+[2*i+1 for i in L]
            v += abs(y)**(2*k)*np.linalg.det(g[np.ix_(b, b)])*moment(I, L)
    value = v*w*np.exp(f.log_heavy)*np.linalg.det(D)*np.linalg.det(A)
    delta = np.log(value/exact)/n
    close(delta.imag, 0)
    norm = float((np.dot(steps, steps)*np.trace(H@H)/(2*n)).real)
    return float(delta.real), norm


class Refinement(TestCase):
    def test_ordered_gaussian(self):
        a = hot["a"]
        generators = np.concatenate([a.transpose(0, 2, 1), a])
        X = np.vstack([np.einsum("ij,jmn->imn", J[:2], generators[:4]), a[2:]])
        B = np.block([[np.eye(4), np.eye(4), np.zeros((4, 16))],
                      [np.zeros((16, 8)), np.eye(16)]])
        cov = B@lay["covariance"](J, G, 2)@B.T

        @cache
        def weyl(indices):
            if not indices:
                return np.eye(16)
            return sum((-1)**j*generators[k]@weyl(indices[:j]+indices[j+1:])
                       for j, k in enumerate(indices))/len(indices)
        nonzero = 0
        for _ in range(700):
            mask = rng.choice(20, 2*int(rng.integers(9)), replace=False)
            ids = sorted(map(int, mask))
            v = hot["bra"](0).astype(complex)
            for j in ids:
                if j < 4:
                    v = v@(1j*X[j])
            for k in (4, 12):
                v = v@weyl(tuple(j-k for j in ids if k <= j < k+8))
            target = v@hot["bottom"]
            close(pf(cov[np.ix_(ids, ids)]), target)
            nonzero += abs(target) > .01
        self.assertGreater(nonzero, 50)
        print("ordered layer words with nonzero vacuum", nonzero)

    def test_centered_derivative(self):
        x = rng.uniform(-5, 6, size=8)
        steps = np.array([.043, .066, .085])
        velocity = np.array([.041, -.017, -.024])
        self.assertAlmostEqual(np.sum(velocity), 0)

        def log_steps(t, occ):
            r = steps+t*velocity
            return (np.log(1+np.outer(r, (2*occ-1)*x)).sum()
                    +.5*np.dot(r, r)*np.dot(x, x))

        for bits in product((0, 1), repeat=len(x)):
            b = np.array(bits)
            val = 0.
            for s, v in zip(steps, velocity, strict=True):
                val += v*((-s**3*x**4+2*(b-.5)*s**2*x**3)/(1-s*s*x*x)).sum()
            dt = .00002
            close((log_steps(dt, b)-log_steps(-dt, b))/(2*dt), val)

    def test_rates(self):
        for n in (2, 4, 6):
            p = np.array([pressure(n, .27, m) for m in (16, 32, 64, 128)])
            r = p[:, 0]
            improved = p.sum(axis=1)
            self.assertTrue(np.all(r < 0))
            close(r[1:-1]/r[2:], 2., .01)
            close(improved[1:-1]/improved[2:], 4., .017)
            self.assertLess(abs(improved[-1]), abs(r[-1])/200)
            print("rows", n, "raw and corrected errors", r, improved)

    def test_constant(self):
        for shape in ((2,)*4, (2, 4, 2, 2)):
            V = int(np.prod(shape))
            U = np.linalg.qr(rng.normal(size=(V, 4, 2, 2)))[0]
            H = slab["ops"]["hermitian_wilson"](U, shape)
            close(np.trace(H@H), len(H)*13)


if __name__ == "__main__":
    main()
