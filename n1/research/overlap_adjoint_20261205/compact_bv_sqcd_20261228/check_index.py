"""Checks for common_index.md, winding.md and index_current.md.

The index-current check follows all child-slot paths and integrates projector
transport on the first split of a 2^4 box. Finite checks complement the general
proofs. No physical measure is being replaced by the split matrices.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
import os
from pathlib import Path
from runpy import run_path
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np
from scipy.linalg import block_diag, expm

here = Path(__file__).resolve().parent
op = run_path(str(here / "overlap.py"))
gam, chi = op["GAMMA"], op["CHI"]
I4 = np.eye(4)
planes = list(combinations(range(4), 2))


def close(x, y, tol=2.e-10):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def pauli_shifts(links, dims):
    """Cut covariant shifts, ordered site then color."""
    v, _, r, _ = links.shape
    assert v == prod(dims)
    ans = [np.zeros((v, r, v, r), complex) for _ in dims]
    for x, pos in enumerate(np.ndindex(dims)):
        for i, n in enumerate(dims):
            y = list(pos)
            y[i] = (y[i]+1) % n
            ans[i][x, :, np.ravel_multi_index(tuple(y), dims)] = links[x, i]*(-1 if y[i] == 0 else 1)
    return [t.reshape(v*r, v*r) for t in ans]


def wilson(shifts):
    b = 3*np.eye(len(shifts[0])*4)
    for u, g in zip(shifts, gam):
        b = b - (np.kron(u, I4-g)+np.kron(u.conj().T, I4+g))/2
    return np.kron(np.eye(len(shifts[0])), chi) @ b


def derivative_t(u):
    b = -(np.kron(u, I4-gam[0])+np.kron(u.conj().T, I4+gam[0]))/2
    return np.kron(np.eye(len(u)), chi) @ b


def random_links(ampl, r=1, *, shifted=False):
    rng = np.random.default_rng(426)
    w = rng.normal(size=(16, 4, r, r))+1j*rng.normal(size=(16, 4, r, r))
    gen = (w+w.conj().swapaxes(-1, -2))/2
    if r == 2:
        gen -= np.eye(2)*np.trace(gen, axis1=-1, axis2=-2)[..., None, None]/2
    val, mat = np.linalg.eigh(gen)
    u = (mat*np.exp(1j*ampl*val)[..., None, :]) @ mat.conj().swapaxes(-1, -2)
    if shifted:
        phi = np.array([.29, .52, -.69, -.47])[:, None]*(1 if r == 1 else np.array([1., -1.]))
        u = u @ np.array([np.diag(np.exp(1j*x)) for x in phi])
    return u


def split(links):
    """Old + spectators -> copy -> actual 3 children along direction 0."""
    t = pauli_shifts(links, (2,)*4)
    n = len(t[0])
    e = np.eye(n)
    for i, j in planes:
        defect = t[i] @ t[j] - t[j] @ t[i]
        assert np.linalg.norm(defect, 2) < 1/60
    old = wilson(t)
    empty = np.kron(e, chi)
    end = wilson([-e]+t[1:])
    initial = block_diag(old, empty, empty)
    change0 = block_diag(0*old, end-empty, end-empty)
    diag = np.diag([1., -1., -1.])
    cycle = np.array([[0., 1., 0.], [0., 0., 1.], [1., 0., 0.]])
    rot = cycle @ diag
    alpha = np.arccos((np.trace(rot)-1)/2)
    logrot = (rot-rot.T)*alpha/(2*np.sin(alpha))
    slot = block_diag(t[0], e, e)
    def first(s):
        return initial+s*change0, change0
    def second(s):
        r = expm(s*logrot) @ diag
        u = np.kron(r, e) @ slot
        du = np.kron(logrot @ r, e) @ slot
        return wilson([u]+[np.kron(np.eye(3), y) for y in t[1:]]), derivative_t(du)
    copied, _ = second(1.)
    exact = [np.kron(cycle, e) @ slot]
    for y in t[1:]:
        hol = t[0] @ y @ t[0].conj().T @ y.conj().T
        sv, mat = np.linalg.eigh((hol-hol.conj().T)/(2j))
        log = np.arcsin(sv)
        def frac(s):
            return (mat*np.exp(1j*s*log)) @ mat.conj().T
        close(frac(1), hol)
        # A flattening of (3) can be taken to equal u at 1/3 and 2/3.
        exact.append(block_diag(y, frac(1/3) @ y, frac(2/3) @ y))
    change1 = wilson(exact)-copied
    assert np.linalg.norm(change1, 2) < 4/40
    def third(s):
        return copied+s*change1, change1
    close(first(1.)[0], second(0.)[0])
    close(second(1.)[0], third(0.)[0])
    return first, second, third


def project(hmat, dot=None):
    close(hmat, hmat.conj().T)
    lam, mat = np.linalg.eigh(hmat)
    assert np.min(np.abs(lam)) > .4
    neg = lam < 0
    vm, vp = mat[:, neg], mat[:, ~neg]
    p = vm @ vm.conj().T
    if dot is None:
        return p
    # Differentiate both off-diagonal blocks, without eigenvector derivatives
    # inside either of the highly degenerate spectral subspaces.
    r = vp @ ((vp.conj().T @ dot @ vm)/(lam[neg][None, :]-lam[~neg][:, None])) @ vm.conj().T
    dp = r+r.conj().T
    comm = r-r.conj().T
    close(dp, comm @ p-p @ comm)
    return p, comm


def density(p, dim):
    return p.diagonal().reshape(-1, dim).sum(axis=1).real-dim/2


def flow(matrices, dim):
    p, comm = project(*matrices)
    n = len(p)//dim
    return (2*(comm*p.T).real).reshape(n, dim, n, dim).sum(axis=(1, 3))


def route(averaged):
    # Orientation sign tallied here on a two-site periodic axis. Distinct
    # positive edges in opposite directions remain separate.
    j = np.zeros((16, 4))
    for x, y in product(range(16), repeat=2):
        pos = list(np.unravel_index(x, (2,)*4))
        target = np.unravel_index(y, (2,)*4)
        for i in range(4):
            if target[i] != pos[i]:
                j[np.ravel_multi_index(tuple(pos), (2,)*4), i] += averaged[x, y]/2
                pos[i] = target[i]
    return j


class Index(unittest.TestCase):
    def test_rational_controls(self):
        h, d, j = F("1.0001"), F(1, 40), F("1.027")
        self.assertGreater(h*h*(1-d*d/4), 1)
        self.assertLess(h*F("1.001"), F("1.002"))
        self.assertGreater(j*(1-h*d), 1)
        self.assertLess(j*h+2*h*h*d, F("1.08"))
        self.assertLess((j+2)*h, F("3.04"))
        self.assertLess(2*h*h, F("3.04"))
        self.assertEqual((2*F("1.08")+4*F("3.04"))/4, F("3.58"))
        self.assertGreater(30*(F(".184")-F(".001"))**2, 1)
        self.assertGreater(F(".01179")**2, F(2, 120**2))
        for start, cap in ((F(1, 60), F("1.243")), (F(".01179"), F("1.163"))):
            prior, cost = start, F(1)
            for _ in range(4):
                a = 1+2*F(".184")*F("1.08")*prior
                b = 4*F(".184")*F("3.04")*prior
                c = F("1.002")
                cost *= max(a*a+a*b, b*b+c*c+a*b)
                prior = max(c*prior, prior+F("3.58")*prior**2)
            self.assertLess(cost, cap)
            self.assertLess(prior, F(".02148"))
        self.assertEqual(1-30*d, F(1, 4))
        self.assertEqual(F(1, 2)-4*d, F(2, 5))
        # Certify pi bounds with the alternating series in Machin's formula.
        def arctan(n, k):
            return sum((-1)**i*F(1, (2*i+1)*n**(2*i+1)) for i in range(k))
        lo = 16*arctan(5, 16)-4*arctan(239, 5)
        hi = 16*arctan(5, 17)-4*arctan(239, 4)
        self.assertLess(hi-lo, F(1, 10**19))
        for f, n in ((1, 1136979), (2, 2273957), (3, 3410936)):
            x = lo/(n-1)
            self.assertGreater(4*(n-1)*(x-x**3/6)**2, F(1, 28800*f))
            self.assertLess(4*n*(hi/n)**2, F(1, 28800*f))
            self.assertGreater(n, 10**6)
            # Symbolic diagonal-face witness, with N-1 identical entries.
            winding = (n-1)*(F(1, n)-F(1, n))+(F(1, n)+F(n-1, n))
            self.assertEqual(winding, 1)
            nu_l = -winding**2
            nu_w = 2*f*nu_l
            nu_ad = -2*(n-1)
            self.assertEqual(nu_ad-F(n, f)*nu_w, 2)

    def test_spin_symbol_degree_and_flux_sign(self):
        # Independent Clifford calculation of every unordered plane pairing;
        # the average over sine reflections extracts the even part.
        close(gam[0] @ gam[1] @ gam[2] @ gam[3], chi)
        c = np.array([.1, -.7, .33, .6])
        s = np.sqrt(1-c*c)
        w = 3-np.sum(c)
        jac = w*prod(c)-sum(s[i]**2*prod(np.delete(c, i)) for i in range(4))
        g = np.zeros((6, 6), complex)
        for signs in product((1, -1), repeat=4):
            sn = signs*s
            b = w*I4+1j*sum(t*z for t, z in zip(sn, gam))
            v = np.stack([1j*(gam[i]*sn[j]*c[i]-gam[j]*sn[i]*c[j])
                          - gam[i] @ gam[j]*c[i]*c[j] for i, j in planes])
            g += np.einsum("ij,mjk,nki->mn", chi @ b, v, v)/16
            full = np.block([[np.array([[w]]), sn[None, :]], [sn[:, None], np.diag(c)]])
            close(np.linalg.det(full), jac)
        close(g+g.T, 8*jac*np.fliplr(np.diag([1, -1, 1, 1, -1, 1])))
        # A separate small reference flux. 4^4 is too coarse to meet the
        # rigorous collar cap. The inertia here tests sign, not admissibility.
        n = 4
        dims = (n,)*4
        x = np.array(list(np.ndindex(dims)))
        for sign in (1, -1):
            a = np.zeros(x.shape)
            for i, j, v in ((0, 1, 1), (2, 3, sign)):
                a[:, j] = v*x[:, i]/n**2
                a[:, i] = np.where(x[:, i] == n-1, -v*x[:, j]/n, 0)
            links = np.exp(2j*np.pi*a)[..., None, None]
            t = pauli_shifts(links, dims)
            ev = np.linalg.eigvalsh(wilson(t))
            self.assertGreater(np.min(np.abs(ev)), .4)
            self.assertEqual(-np.sum(np.sign(ev))/2, -sign)

    def test_transport(self):
        # All three homotopies. Check local changes, cut signs, orientation and
        # the routed divergence after collecting child sites. No zero-flux
        # reference is needed for the difference test itself.
        z, w = np.polynomial.legendre.leggauss(18)
        for amplitude in (.0, .0015):
            paths = split(random_links(amplitude, shifted=bool(amplitude)))
            diff = np.zeros(48)
            integral = np.zeros((48, 48))
            for path in paths:
                step = sum(weight*flow(path((1+t)/2), 4)/2 for t, weight in zip(z, w))
                change = density(project(path(1.)[0]), 4)-density(project(path(0.)[0]), 4)
                close(step.sum(axis=1), change, 5.e-12)
                close(step+step.T, 0, 1.e-12)
                diff += change
                integral += step
            if not amplitude:
                close(diff, 0, 5.e-13)
                reference = integral
            else:
                self.assertGreater(np.linalg.norm(diff), 1.e-10)
                block = (integral-reference).reshape(3, 16, 3, 16).sum(axis=(0, 2))
                j = route(block)
                shifts = pauli_shifts(np.ones((16, 4, 1, 1)), (2,)*4)
                div = sum((np.eye(16)-np.abs(t.T)) @ j[:, i] for i, t in enumerate(shifts))
                close(div, diff.reshape(3, 16).sum(axis=0), 8.e-12)
                self.assertGreater(np.linalg.norm(div), 1.e-11)

    def test_small_ap_control(self):
        # Vanishing signal control on the very small unshifted AP grid.
        for r in (1, 2):
            paths = split(random_links(.001, r))
            for f in paths:
                self.assertLess(np.linalg.norm(flow(f(.37), 4*r)), 3.e-12)

    def test_noncommuting_slot_gauge_and_quadratic_gain(self):
        # Use the third path on a shifted background to exhibit a nonzero
        # quadratic response. Individual winding paths about such a background
        # are not subject to the local Taylor bound in section 4.
        vals = []
        for r in (1, 2):
            flat = flow(split(random_links(0., r, shifted=True))[2](.37), 4*r)
            vals.clear()
            for a in (.001, .0005, .00025):
                links = random_links(a, r, shifted=True)
                values = flow(split(links)[2](.37), 4*r)
                conjugated = flow(split(links.conj())[2](.37), 4*r)
                close(conjugated, values, 4.e-14)
                v = len(links)
                site = random_links(.67, r)[:, 0]
                transformed = np.empty_like(links)
                for mu in range(4):
                    y = np.roll(np.arange(v).reshape((2,)*4), -1, axis=mu).ravel()
                    transformed[:, mu] = site @ links[:, mu] @ site[y].conj().swapaxes(-1, -2)
                close(flow(split(transformed)[2](.37), 4*r), values, 4.e-14)
                vals.append(np.linalg.norm(values-flat))
            self.assertGreater(vals[-1], 1.e-13)
            close(np.array(vals[1:])/vals[:-1], .25, .005)


if __name__ == "__main__":
    unittest.main(verbosity=2)
