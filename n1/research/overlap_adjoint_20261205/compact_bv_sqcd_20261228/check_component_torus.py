"""Saturated cubical images and phase-shifted overlap in component_torus.md."""
from itertools import combinations, product
from math import prod
from unittest import TestCase, main

import numpy as np
from sympy import Matrix, Rational, diag, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form


def cochain(n, matrices, degree):
    # Assemble from the incidence formula at every face, putting all
    # nonidentity maps on seams. No reduction to the single-vertex torus.
    x = list(product(range(n), repeat=4))
    face = list(combinations(range(4), degree))
    cell = list(combinations(range(4), degree+1))
    r = matrices[0].rows
    d = zeros(r*len(x)*len(cell), r*len(x)*len(face))
    for j, t in enumerate(x):
        for k, f in enumerate(cell):
            z = r*(j*len(cell)+k)
            for b, i in enumerate(f):
                f0 = face.index(f[:b]+f[b+1:])
                s = (-1)**b
                y = t[:i]+((t[i]+1) % n,)+t[i+1:]
                L = matrices[i] if t[i] == n-1 else eye(r)
                l = r*(x.index(y)*len(face)+f0)
                v = r*(j*len(face)+f0)
                d[z:z+r, l:l+r] += s*L
                d[z:z+r, v:v+r] -= s*eye(r)
    return d


def saturation(d, metric):
    """Square of the covolume of im_R(d) intersected with integral cochains."""
    h = hermite_normal_form(d)
    # The index is the gcd of full minors, computable on the row lattice.
    t = hermite_normal_form(h.T).det()
    return h.cols, t, (h.T*metric*h).det(method="domain-ge")/t**2


def symbol(n, theta):
    grid = np.asarray(theta, dtype=float)[:, None]+np.arange(n)
    k1 = 4*np.sin(np.pi*grid/n)**2
    sine = np.sin(2*np.pi*grid/n)**2
    def energy(arr):
        return sum(z.reshape((1,)*i+(n,)+(1,)*(3-i)) for i, z in enumerate(arr))
    k = energy(k1)
    w = k/2-1
    omega = np.sqrt(w*w+energy(sine))
    d = (1+w/omega)/2
    assert np.all((k == 0) == (d == 0))
    m = k > 0
    return np.log(k[m]).sum(), np.log(d[m]).sum()


class Volume(TestCase):
    def test_covolume(self):
        for n in (1, 2):
            for A, Q, fixed, t1, t2, ca2 in [
                    (eye(1), Matrix([[4]]), 1, 1, 1, Rational(1, 64)),
                    (-eye(1), Matrix([[4]]), 0, 2, 8, Rational(1, 16)),
                    (Matrix([[0, 1], [1, 0]]), eye(2), 1, 1, 1, Rational(1, 2)),
                    (Matrix([[0, -1], [1, -1]]), Matrix([[2, -1], [-1, 2]]),
                     0, 3, 27, Rational(1, 81))]:
                r, volume = Q.rows, n**4
                self.assertEqual(A.T*Q*A, Q)
                actions = [A, eye(r), eye(r), eye(r)]
                d0, d1 = (cochain(n, actions, k) for k in (0, 1))
                self.assertTrue((d1*d0).is_zero_matrix)
                M = diag(*([Q]*volume))
                V, B = diag(*([M]*4)), diag(*([M]*6))
                r0, i1, v1 = saturation(d0, V)
                r1, i2, v2 = saturation(d1, B)
                self.assertEqual((r0, r1), (r*volume-fixed, 3*(r*volume-fixed)))
                self.assertEqual((i1, i2), (t1, t2))
                # Exact pseudo-determinant by the first nonzero coefficient.
                lap = M.inv()*d0.T*V*d0
                delta = abs(lap.charpoly().all_coeffs()[-1-fixed])
                self.assertNotEqual(delta, 0)
                self.assertEqual(v2, Q.det()**(3*volume)*delta**2*ca2/n**(4*fixed))
                print("n =", n, "action", A.tolist(), "torsion", i1, i2,
                      "c^2", ca2, "b_1^2", v1, "b_2^2", v2)

    def test_fermion_grid(self):
        zero = (0.,)*4
        ap = (0.5,)*4
        other = [(0.5, 0., 0., 0.), (1/3, 1/4, 0., -1/3)]
        last = []
        for n in (6, 12, 24, 36):
            k0, p0 = symbol(n, zero)
            ks, ps = symbol(n, ap)
            c = np.exp(k0-ks)/n**2
            # In the zero-mode case keep the reduced Pfaffian ratio.
            b = p0-ps-np.log(4*n*n*c)
            err = [abs(b)]
            for shift in other:
                k, p = symbol(n, shift)
                err.append(abs(p-ps-(k-ks)))
            corrected = c*np.exp(-b/3)
            print("n =", n, "c(AP)", c, "corrected", corrected, "phase errors", err)
            self.assertLess(abs(corrected-0.11494357262429413)*n**4, 25)
            self.assertLess(max(err)*n**2, 40)
            last.append((c, max(err)))
        self.assertLess(abs(corrected-0.11494357262429413), 0.000015)
        self.assertLess(abs(last[-1][0]-0.11494357262429413)*36**2, 1)
        self.assertLess(last[-1][1], last[0][1]/15)

    def test_central_extension(self):
        F = list(product(range(2), repeat=2))
        count = sum(prod(int((p[0]*q[1]-p[1]*q[0]) % 2 == 0)
                         for p, q in combinations(a, 2)) for a in product(F, repeat=4))
        self.assertEqual(count, 46)


if __name__ == "__main__":
    main()
