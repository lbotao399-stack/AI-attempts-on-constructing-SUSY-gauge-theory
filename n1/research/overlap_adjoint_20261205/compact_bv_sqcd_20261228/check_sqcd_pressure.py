"""Coefficient on the holomorphic ray in sqcd_pressure.md."""
from itertools import combinations
from math import comb
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

bp = run_path(str(Path(__file__).with_name("check_sqcd_pole.py")))
perturb, killing, close = (bp[k] for k in ("perturb", "killing", "close"))


def mixed(D, r):
    B = np.eye(len(D))-D
    c = 0j
    for keep in combinations(range(len(D)), r):
        A = B.copy()
        A[:, keep] = D[:, keep]
        c += np.linalg.det(A)
    return c


def coeff(D, r):
    # Exact Fourier projection up to rounding. The polynomial degree is <= n.
    U = np.exp(2j*np.pi*np.arange(len(D)+1)/(len(D)+1))
    vals = np.linalg.det(np.eye(len(D)) + (U[:, None, None]-1)*D)
    return np.mean(vals*U**(-r))


def ray(D, e, z):
    # The inverse in a continuation is analytic, not a conjugate transpose.
    gam = bp["op"]["spin_lift"](bp["G"], bp["V"], len(D)//8)
    h = gam@(2*D-np.eye(len(D)))
    return .5*(np.eye(len(D)) + gam@bp["expm"](z*e)@h@bp["expm"](-z*e))


class Complement(TestCase):
    def test_deletions(self):
        for D, r in [(bp["br"], 2), (bp["h"], 4), (bp["Dfree"], 0)]:
            e = killing(len(D)//8)
            for t in [0., .025, -.37, 1.]:
                A = perturb(D, e, t)
                close(A, ray(D, e, t))
                s = np.linalg.svd(np.eye(len(D))-A, compute_uv=False)
                close(s[len(D)-r:])
                self.assertGreater(s[len(D)-r-1], .01)
                p = np.prod(s[:len(D)-r])
                close(coeff(A, r), p, 1.e-10)
                if r:
                    close(coeff(A, r-1), 0., 1.e-10)
                # Cauchy's mean value formula on a transverse complex circle.
                c = np.mean([coeff(ray(D, e, z), r) for z in
                             t+.3*np.exp(2j*np.pi*np.arange(18)/18)])
                close(c, p, 2.e-11)

    def test_more_ones(self):
        D = np.kron(np.eye(2), np.diag([0., 0., 1., 1.]))
        A = perturb(D, killing(1), .14)
        close(coeff(A, 2), 0.)
        close(mixed(A, 2), 0.)
        close(coeff(A, 4), 1.)

    def test_column_bound(self):
        D = bp["br"]
        e = killing(5)
        s = np.linalg.svd(np.eye(len(D))-D, compute_uv=False)
        for z in [.03, 1j, -.24-.61j]:
            A = ray(D, e, z)
            delta = np.linalg.norm(A-D, 2)
            for r in [0, 2]:
                c = coeff(A, r)
                close(c, mixed(A, r), 1.e-11)
                bound = comb(len(D), r)*(1+delta)**r*np.prod(s[:len(D)-r]+delta)
                self.assertLessEqual(abs(c), bound + 1.e-12)


if __name__ == "__main__":
    main()
