"""Compare independent chiral and Clifford computations for charged N=2 matter."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

m = run_path(str(Path(__file__).with_name("hyper_model.py")))
FullHyper, cl, op = m["FullHyper"], m["cl"], m["op"]


def close(x, y, tol=2.e-11):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


class Algebra(TestCase):
    def test_chiral_potential(self):
        rng = np.random.default_rng(853)
        for n, f, u in [(1, 2, True), (2, 3, False), (3, 4, True), (4, 1, False)]:
            theory = FullHyper.sqcd(n, f, u)
            phi = rng.normal(size=(5, theory.n))+1j*rng.normal(size=(5, theory.n))
            g = .83
            W, w, H = theory.superpotential(phi, g)
            a, b = theory.split(phi)
            h = theory.h//2
            q, bt = (b[:, :h]+1j*b[:, h:])/np.sqrt(2), (b[:, :h]-1j*b[:, h:])/np.sqrt(2)
            close(theory.from_pair(a, q, bt), phi)
            generators = theory.t[:, :h, :h]+1j*theory.t[:, h:, :h]
            close(W, g*np.sqrt(2)*np.einsum("ba,bi,aij,bj->b", a, bt, generators, q))
            close(H, H.swapaxes(-1, -2))
            direction = rng.normal(size=phi.shape)+1j*rng.normal(size=phi.shape)
            W2, w2, _ = theory.superpotential(direction, g)
            W3, w3, _ = theory.superpotential(phi+direction, g)
            close(W3-W-W2, (w*direction+w2*phi).sum(axis=-1))
            close(w3-w-w2, np.einsum("bij,bj->bi", H, direction))
            D = op["moment"](phi, theory.generators)
            cost = .5*g*g*(D**2).sum(-1)+np.linalg.norm(w, axis=-1)**2
            close(cost, .5*g*g*(theory.constraints(phi)**2).sum(-1))
            _, v = theory.split(direction)
            d = (theory.moments(b+v)-theory.moments(b-v))/2
            orbit = np.einsum("aij,bj->bai", theory.t, b)
            K = orbit.conj()@theory.J.T
            normal = np.stack([1j*orbit, -K, -1j*K], axis=1)
            close(d, 2*np.einsum("bsai,bi->bsa", normal.conj(), v).real)

    def test_alternating_correction(self):
        theory = FullHyper.sqcd(1, 2, True)
        X = np.eye(theory.h)
        bracket = np.einsum("aij,bi,cj->cba", theory.t, X, X)
        omega = (bracket[0, 1]@bracket[2, 3]-bracket[0, 2]@bracket[1, 3]
                 +bracket[0, 3]@bracket[1, 2])
        self.assertAlmostEqual(abs(omega), .5)
        total = (np.linalg.norm(bracket[0, 1]+bracket[2, 3])**2
                 +np.linalg.norm(bracket[0, 2]-bracket[1, 3])**2
                 +np.linalg.norm(bracket[0, 3]+bracket[1, 2])**2)
        self.assertAlmostEqual(total, (bracket**2).sum()/2+2*omega)

    def test_spin_equation_and_mixed_ghost(self):
        rng = np.random.default_rng(184)
        for n, f, u in [(1, 2, True), (2, 2, False), (3, 1, True)]:
            h = FullHyper.sqcd(n, f, u)
            for _ in range(6):
                phi = rng.normal(size=h.n)+1j*rng.normal(size=h.n)
                psi = rng.normal(size=(4, h.d+h.n))+1j*rng.normal(size=(4, h.d+h.n))
                B = h.vector_slots(np.zeros((4, h.d)), phi)
                spin = h.spin_slots(psi)
                Dspin = h.bracket(B[:, None, :], spin[None, :, :])
                equation = np.einsum("aij,ajk->ik", cl["upper"], Dspin)
                # In canonical spin units the Hessian of the exponent is
                # twice the unscaled L vertex.
                Y = h.vertex(phi)
                expected = 2*(op["CP"]@psi@Y.T+op["CM"]@psi@Y.conj().T)
                close(h.spin_slots(expected), equation)
                close(h.restrict(equation), expected)
                # Constant potentials include all connection and commutator terms.
                B[:4, :h.d] = rng.normal(size=(4, h.d))
                Dspin = h.bracket(B[:, None, :], spin[None, :, :])
                equation = np.einsum("aij,ajk->ik", cl["upper"], Dspin)
                F = h.bracket(B[:, None, :], B[None, :, :])
                z = np.pad(rng.integers(-2, 3, size=8), (0, 8))
                V, M = cl["closure"](z)
                self.assertGreater(abs(V[4])+abs(V[9]), 0.)
                T = z@cl["lower"]
                close(T@M, 0.)
                hit = .5*np.einsum("abi,abj->ij", cl["two"]@z, F)
                close(hit, h.spin_slots(h.restrict(hit)))
                ell = T@spin
                dF = (h.bracket(ell[:, None, :], B[None, :, :])
                      +h.bracket(B[:, None, :], ell[None, :, :]))
                sq_spin = .5*np.einsum("abi,abj->ij", cl["two"]@z, dF)
                close(sq_spin+np.einsum("a,aij->ij", V, Dspin)+M@equation, 0.)
                close(T@hit+np.einsum("a,abj->bj", V, F), 0.)
                close(M@spin, h.spin_slots(h.restrict(M@spin)))
                close(M@equation, h.spin_slots(h.restrict(M@equation)))


if __name__ == "__main__":
    main()
