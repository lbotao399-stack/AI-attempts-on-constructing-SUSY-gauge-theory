"""Tail, sign, and full-box checks for extended_mass.md."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

model = run_path(str(Path(__file__).with_name("extended_model.py")))
op = model["op"]


def logp(D, V):
    phase, logabs = op["log_pfaffian"](op["spin_lift"](op["C"], V, len(D)//(4*V))@D)
    np.testing.assert_allclose(phase, 1, atol=1.e-11)
    return logabs


def adjoint_twist(V, angles):
    R = np.zeros((4, 3, 3))
    R[:, 0, 0] = R[:, 1, 1] = np.cos(angles)
    R[:, 0, 1] = -np.sin(angles)
    R[:, 1, 0] = np.sin(angles)
    R[:, 2, 2] = 1
    return np.tile(R, (V, 1, 1, 1))


class ExtendedMass(TestCase):
    def test_odd_block_against_original(self):
        rng = np.random.default_rng(7413)
        for p in (2, 6):
            k = p//2
            h = k+1
            for N in (2, 3):
                T = model["structure_su"](N)
                d = len(T)
                matter = np.array([np.kron(np.eye(k), t) for t in T])
                g = .37
                v = rng.normal(size=(p, d))
                phi = (v[::2]+1j*v[1::2])/np.sqrt(2)
                Hess = np.zeros((k*d, k*d), complex)
                if k == 3:
                    for i in range(3):
                        j, l = (i+1) % 3, (i+2) % 3
                        Hess[d*j:d*(j+1), d*l:d*(l+1)] = (
                            -1j*np.sqrt(2)*g*np.einsum("a,aij->ij", phi[i], T))
                    Hess += Hess.T
                A = op["sqcd_matrix"](np.zeros((4*d, 4*d)), np.zeros((4*k*d, 4*k*d)),
                                      phi.reshape(1, -1), matter, g/np.sqrt(2), Hess[None])
                old = np.r_[np.arange(4*d), 8*d+np.arange(4*k*d).reshape(
                    4, k, d).transpose(1, 0, 2).ravel()]
                S = model["internal"](p)
                ad = np.einsum("ia,akl->ikl", v, T)
                new = (g/2)*np.einsum("iab,ikl->akbl", S, ad).reshape(4*h*d, 4*h*d)
                np.testing.assert_allclose(new, A[np.ix_(old, old)], atol=1.e-14)
                # All spin entries are dyadic in the real-scalar convention.
                np.testing.assert_array_equal(S@S.conj().transpose(0, 2, 1),
                                              np.repeat(np.eye(4*h)[None], p, axis=0))
                freq = rng.normal(size=p)
                M = np.einsum("a,aij->ij", freq, S)
                self.assertAlmostEqual(np.linalg.det(M)/np.linalg.norm(freq)**(4*h), 1.)
                skew = np.kron(np.array([[0, -1], [1, 0]]), M)
                phase, logabs = op["log_pfaffian"](skew)
                self.assertAlmostEqual(phase, 1.)
                self.assertAlmostEqual(logabs, 4*h*np.log(np.linalg.norm(freq)))

    def test_root_volume_and_normal_map(self):
        rng = np.random.default_rng(9316)
        for p in (2, 6):
            for count in (1, 2, 7):
                for zero in (False, True):
                    a = rng.normal(size=(count, p))
                    if zero:
                        a[0] = 0
                    for x in a:
                        orbit = np.kron(x[:, None], np.eye(2))
                        normal = np.kron(np.array([x[i]*np.eye(p)[j]-x[j]*np.eye(p)[i]
                                                   for i in range(p) for j in range(i+1, p)]),
                                         np.eye(2))
                        np.testing.assert_allclose(normal@orbit, 0, atol=1.e-14)
                        np.testing.assert_allclose(normal.T@normal+orbit@orbit.T,
                                                   np.eye(2*p)*(x@x), atol=1.e-14)
                    for V in (16, 64, 4**4):
                        poles = (p+2)*V-(3*V+1)-(p-1)*(V-1)
                        self.assertEqual(poles, p-2)
                        self.assertEqual(1-4-(p-1)+(p+2), 0)
                        self.assertEqual(1+poles-(p-1), 0)
                        self.assertEqual((p-1)+4-p, 3)
                        self.assertEqual(p+2-(p-1), 3)

    def test_full_ap_box(self):
        shape = (2,)*4
        V, g = 16, .71
        T = model["structure_su"](2)
        links = adjoint_twist(V, [.44, -.21, .12, .5])
        free = op["overlap"](links[:, :, 2:, 2:], shape)[0]
        charged = op["overlap"](links[:, :, :2, :2], shape)[0]
        p0 = logp(free, V)
        complement = logp(np.eye(len(charged))-charged, V)
        rng = np.random.default_rng(1042)
        for p in (2, 6):
            h = (p+2)//2
            q = rng.normal(size=p)
            q *= 2.3/np.linalg.norm(q)
            offset = rng.normal(size=(V, p))
            offset[0] = 0
            B = rng.normal(size=(V, p, 2))
            B -= np.einsum("i,xij,k->xkj", q, B, q)/(q@q)
            # Canonical SU(2) basis has adjoint root frequency 1.
            limit = np.sum(B*B)*(q@q)
            for b in (None, 1):
                errors = []
                for scale in (1.e3, 1.e6):
                    v = np.concatenate([B/scale, (scale*q+offset)[:, :, None]], axis=2)
                    self.assertLess(abs(model["quartic"](v, T)/limit-1), 7/scale)
                    D = model["doubled"](v, links, shape, T, g, b,
                                         [scale**(-.5), scale**(-.5), 1])
                    phase, logabs = D.log_pfaffian()
                    expect = 2*V*(p+2)*np.log(scale*g*np.linalg.norm(q)/2)+h*p0
                    if b is None:
                        expect += h*complement
                    errors.append(abs(phase*np.exp(logabs-expect)-1))
                    self.assertGreater(D.gap, 1.)
                    # A marked L uses no algebraic partner in these coordinates.
                    slots = rng.normal(size=(2, len(D.scale)))
                    rows = D.rows(slots, slots@D.transforms)
                    np.testing.assert_allclose(rows[:, len(D.scale):], 0, atol=1.e-14)
                print("real columns", p, "original" if b is None else "filtered",
                      "relative errors", [float(x) for x in errors])
                self.assertLess(errors[-1], .001)
                self.assertLess(errors[-1], errors[0]/100)


if __name__ == "__main__":
    main()
