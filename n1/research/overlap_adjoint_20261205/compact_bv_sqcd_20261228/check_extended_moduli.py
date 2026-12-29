"""Moving-background BV contact and SU(2) frame tests."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

base = Path(__file__).parent
cl = run_path(str(base/"extended_abelian.py"))
gr = run_path(str(base/"graded.py"))


def laplacian(P):
    # q even, q* odd, c odd, c* even.
    return P.odd(0).even(0)-P.even(1).odd(1)


def cartan(v):
    n = np.linalg.eigh(v.T@v)[1][:, -1]
    return v@(n*np.sign(n[-1]))


class Moduli(TestCase):
    def test_bracket(self):
        (qstar, c, psi, hstar), (q, cstar) = gr["variables"](4, 2)
        one = gr["unit"](2)
        for s in (2, 7, 300):
            K = -s*cstar*q
            J = (one+gr["Fraction"](1, s)*qstar*psi)*(one+hstar*c)
            contact = laplacian(K*J)-K*laplacian(J)-laplacian(K)*J
            link = -s*q*hstar*J
            displacement = -cstar*psi*J
            self.assertEqual(contact, link+displacement)
            self.assertEqual(contact.odd(3).odd(2).odd(1).even(1), one)

    def test_rigid_and_local(self):
        rng = np.random.default_rng(1247)
        for h in (2, 4):
            n = 4*h
            nonzero = 0
            for i in range(30):
                z = np.pad(rng.integers(-2, 3, size=n), (0, 16-n))
                T0 = z@cl["lower"]
                V0, M0 = cl["closure"](z)
                self.assertFalse(np.any(T0@M0))
                for zx in (z, -z, np.pad(rng.integers(-2, 3, size=n), (0, 16-n))):
                    Tx = zx@cl["lower"]
                    Vx, Mx = cl["closure"](zx)
                    f0 = T0[4:, :n]
                    raw = Vx[4:]@Tx[4:, :n]+Vx[:4]@Tx[:4, :n]
                    sc2 = raw-Vx[4:]@f0
                    moving = -(Vx[4:]@f0)
                    self.assertFalse(np.any(-sc2+moving))
                    self.assertFalse(np.any(Tx@Mx))
                    if np.array_equal(zx, z) or np.array_equal(zx, -z):
                        self.assertFalse(np.any(Vx-V0))
                        self.assertTrue(np.array_equal(moving, V0[:4]@T0[:4, :n]))
                        nonzero += int(np.any(sc2))
            self.assertGreater(nonzero, 20)

    def test_moving_cartan(self):
        rng = np.random.default_rng(2871)
        for p in (2, 6):
            q = rng.normal(size=p)
            q /= np.linalg.norm(q)
            B = rng.normal(size=(p, 2))
            B -= np.outer(q, q@B)
            dv = rng.normal(size=(p, 3))
            errors = []
            for scale in (8., 16., 32., 64.):
                v = np.column_stack((B/scale, scale*q))
                np.testing.assert_allclose(cartan(v), scale*q, atol=1.e-13)
                # Derivative of the top color eigenspace of v^T v.
                dframe = np.linalg.solve(scale**2*np.eye(2)-B.T@B/scale**2,
                                         (dv.T@v+v.T@dv)[:2, 2])
                velocity = dv[:, 2]+B@dframe/scale
                step = 1.e-5
                finite = (cartan(v+step*dv)-cartan(v-step*dv))/(2*step)
                np.testing.assert_allclose(velocity, finite, atol=3.e-9)
                errors.append(np.linalg.norm(velocity-dv[:, 2]))
            self.assertLess(errors[-1], errors[0]/40)


if __name__ == "__main__":
    main()
