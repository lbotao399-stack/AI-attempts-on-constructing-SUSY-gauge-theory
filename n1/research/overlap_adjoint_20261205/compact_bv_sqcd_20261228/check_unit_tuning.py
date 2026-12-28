"""Unit-mass tuning for real, complex and quaternionic column modules."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import expm

op = run_path(str(Path(__file__).with_name("overlap.py")))
V = 16
d0 = op["overlap"](np.ones((V, 4, 1, 1)), (2,)*4)[0]
quat = np.array([[[1., 0.], [0., 1.]], [[1j, 0.], [0., -1j]],
                 [[0., 1.], [-1., 0.]], [[0., 1j], [1j, 0.]]])


def close(a, b, tol=2.e-9):
    np.testing.assert_allclose(a, b, rtol=tol, atol=tol)


def generators(d, group):
    # Orthonormal blocks for -2 Re tr of the faithful d or 2d matrices.
    z = np.eye(d)
    if group in ["U", "SU"]:
        gens = list(op["su_generators"](d))
        if group == "U":
            gens.append(1j*z/np.sqrt(2*d))
    elif group == "O":
        gens = [np.outer(z[i], z[j])-np.outer(z[j], z[i])
                for i, j in combinations(range(d), 2)]
        gens = [x/2 for x in gens]
    elif group == "Sp":
        gens = []
        for i, j in combinations(range(d), 2):
            for q in quat:
                x = np.kron(np.outer(z[i], z[j]), q)
                gens.append((x-x.conj().T)/np.sqrt(8))
        for i in range(d):
            for q in quat[1:]:
                gens.append(np.kron(np.outer(z[i], z[i]), q)/2)
    else:
        raise ValueError("choose O, U, SU or Sp")
    return np.array(gens)


def spectrum(d, group, lengths):
    gens = generators(d, group)
    flat = gens.reshape(len(gens), -1)
    close(2*(flat@flat.conj().T).real, np.eye(len(gens)))
    f = len(lengths)
    slots = np.arange(f)*(2 if group == "Sp" else 1)
    image = gens[:, :, slots]*np.array(lengths)
    real = np.hstack((image.real.reshape(len(gens), -1),
                      image.imag.reshape(len(gens), -1)))
    s = np.linalg.svd(real, compute_uv=False)
    return np.sort(s[s>1.e-8])


class Tuning(TestCase):
    def test_equal(self):
        cases = 0
        for d in range(2, 9):
            for group, a in (("O", 1), ("U", 2), ("Sp", 4), ("SU", 2)):
                c = 4. if group == "Sp" else 2.
                for f in range(1, d):
                    x = spectrum(d, group, [2.7]*f)
                    q = f*(d-f)*a
                    fixed = {"O": f*(f-1)//2, "U": f*f, "Sp": f*(2*f+1),
                             "SU": f*f-1}[group]
                    target = [1.]*q+[np.sqrt(2.)]*fixed
                    if group == "SU":
                        target.append(np.sqrt(2*(d-f)/d))
                    close(x*np.sqrt(2*c)/2.7, np.sort(target))
                    cases += 1
        self.assertEqual(cases, 112)

    def test_unequal(self):
        # SO(6) -> SO(4), two independent norms in the charged rows.
        x = spectrum(6, "O", [1., 2.])
        close(x, np.array([.5]*4+[1.]*4+[np.sqrt(5)/2]))
        self.assertGreater((x[4]-x[0])/(x[4]+x[0]), .32)

    def test_whole_spin_integral(self):
        # SO(3) -> SO(2) with a real length-two column. Identify so(3) with
        # the defining vector via the oriented cross product basis.
        gens = np.array([np.cross(e, np.eye(3)).T for e in np.eye(3)])/2
        w = 2*np.eye(3)[2]
        free, w0 = op["log_pfaffian"](np.kron(np.eye(V), op["C"])@d0)
        close(free, 1.)
        for angle in [0., .38, 1.11]:
            h = expm(angle*gens[2])
            links = np.tile(h, (V, 4, 1, 1))
            D = op["overlap"](links, (2,)*4)[0]
            R = 10.**(2+angle)
            M = op["sqcd_matrix"](D, D, np.tile(R*w, (V, 1)), gens, 1/R)
            phase, logabs = op["log_pfaffian"](M)
            close(phase, 1.)
            close(logabs, 2*w0)
            # Universal neutral principal propagator even at shifted links.
            rows = np.eye(len(M))[[2, 5, 8, 11]]
            a = rows@np.linalg.solve(M, rows.T)
            close(a, np.linalg.inv(np.kron(np.eye(V), op["C"])@d0)[:4, :4])


if __name__ == "__main__":
    main()
