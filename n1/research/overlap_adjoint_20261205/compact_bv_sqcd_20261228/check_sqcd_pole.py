"""A synthetic, exact-index SU(3) -> SU(2) test on the full doubled forms.

The finite GW blocks test the matrix algebra. They are not alleged to be the
Wilson overlap of a tiny topological lattice. The supported-link existence
argument is in complement_kernel.md.
"""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np
from scipy.linalg import block_diag, expm

op = run_path(str(Path(__file__).with_name("overlap.py")))
rng = np.random.default_rng(10225)
C, G = op["C"], op["CHI"]
J = -C@G
V = 2
I = np.eye(4*V)
eye = np.eye(4)
Dfree = np.kron(np.eye(V), np.kron([[.8, .4], [-.4, .8]], np.eye(2)))
g = []
for v in np.vstack((np.eye(2), 1j*np.eye(2))):
    x = np.zeros((3, 3), complex)
    x[1:, 0] = v
    g.append((x-x.conj().T)/2)
g.append(1j*np.diag([2, -1, -1])/np.sqrt(12))
for t in op["su_generators"](2):
    g.append(block_diag(0., t))
g = np.array(g)
W = op["realify"](g)
lift = lambda a, n: np.kron(a, np.eye(n))


def close(x, y=0., tol=4.e-9):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def integrate(A):
    s, w = op["log_pfaffian"](A)
    return s*np.exp(w)


def glue(n, parts):
    a = np.zeros((8*n, 8*n), complex)
    i = np.arange(8*n).reshape(8, n)
    for cols, D in parts:
        b = i[:, cols].ravel()
        a[np.ix_(b, b)] = D
    return a


def index(a):
    n = len(a)//8
    gam = op["spin_lift"](G, V, n)
    c = op["spin_lift"](C, V, n)
    close(a.T@c, c@a)
    close(a.conj().T, gam@a@gam)
    close(a@gam+gam@a, 2*a@gam@a)
    return np.trace(gam@(np.eye(len(a))-a)).real


def make_blocks():
    # Fundamental index one, complementary nullity one. The dual is recovered
    # by J K, so the realification has two copies of the complementary zero.
    df = lift(Dfree, 2)
    df[np.ix_([0, 4], [0, 4])] = np.diag([0., 1.])
    z = np.kron(I, np.vstack((np.eye(2), -1j*np.eye(2))))/np.sqrt(2)
    j = op["spin_lift"](J, V, 2)
    real = z@df@z.conj().T+z.conj()@(j@df.conj()@j.T)@z.T
    # Adjoint of the unbroken SU(2), index four.
    h = glue(3, [([0], np.kron(np.eye(V), np.diag([0., 0., 1., 1.]))),
                 ([1, 2], lift(Dfree, 2))])
    broken = glue(5, [(range(4), real), ([4], Dfree)])
    dg = glue(8, [(range(5), broken), ([5, 6, 7], h)])
    dw = glue(6, [([1, 2, 4, 5], real), ([0, 3], lift(Dfree, 2))])
    return dg, dw, h, broken


dg, dw, h, br = make_blocks()


def killing(n):
    j = op["spin_lift"](J, V, n)
    z = rng.normal(size=j.shape)+1j*rng.normal(size=j.shape)
    u = z+j@z.conj()@j.T
    return .018*(u-u.conj().T)


eg, ew = killing(8), killing(6)


def perturb(d, e, step):
    u = expm(step*e)
    gamma = op["spin_lift"](G, V, len(d)//8)
    one = np.eye(len(d))
    return .5*(one+gamma@u@gamma@(2*d-one)@u.conj().T)


def with_source(A, n, t):
    a = 8*n
    A[a:2*a, a:2*a] += t*op["spin_lift"](op["CP"], V, n)
    return A


def reference():
    C0 = np.kron(np.eye(V), C)
    ch = lift(C0, 3)
    ah = np.block([[ch@h-ch, ch], [ch, -ch]])
    wh = integrate(with_source(ah, 3, 1.))
    w0 = integrate(C0@Dfree)
    s = np.linalg.svd(np.eye(len(br))-br, compute_uv=False)
    close(s[-2:])
    assert s[-3] > .01
    # exp(source) coefficient: 1/2! relative to two identical profiles.
    return 2*wh*w0*np.prod(s[:-2])


def evaluate(step, q, source=1., varying=True):
    phi = np.zeros((2, 6), complex)
    phi[:, 0] = q/step
    if varying:
        phi[1, 0] += .11+.32j
        phi[:, [1, 2, 3, 4, 5]] += 1j*step*np.array([.3, -.1, .27, -.62, .29])
        gluino = perturb(dg, eg, step)
        matter = perturb(dw, ew, step)
    else:
        gluino, matter = dg, dw
    A = op["sqcd_matrix"](gluino, matter, phi, W, 1., summed=True)
    A = with_source(A, 8, source)
    # Rescale only the broken L_lambda entries in the full doubled form.
    r = np.ones(len(A))
    r[64:128].reshape(8, 8)[:, :5] = step
    spin = integrate(r[:, None]*A*r)
    meson = phi[0]@phi[0]/2
    Dw = (abs(q)/2)**4*abs(q)/np.sqrt(3)
    return spin*meson/Dw**(4*V)


class ChiralPole(TestCase):
    def test_indices(self):
        close(-2*np.einsum("aij,bji->ab", g, g), np.eye(8))
        close(index(br), 2.)
        close(index(h), 4.)
        for step in [0., .011, .43]:
            close(index(perturb(dg, eg, step)), 6.)
            close(index(perturb(dw, ew, step)), 2.)
        self.assertGreater(reference().real, 0.)

    def test_unscaled_word(self):
        target = reference()
        for q in [1.93, 2.73*np.exp(.71j), 1.51*np.exp(-1.03j)]:
            for varying in [False, True]:
                old = 1.e4
                for step in [.01, .0025, .000625, .00015625]:
                    ans = evaluate(step, q, varying=varying)
                    err = abs(ans/target-1.)
                    self.assertLess(err, old*.55)
                    old = err
                self.assertLess(old, .001)
                close(evaluate(step, q, .37, varying=varying)/ans, .37**2, 1.e-7)

    def test_first_variations_on_forced_rows(self):
        for D, A in [(dg, eg), (dw, ew)]:
            H = op["spin_lift"](G, V, len(D)//8)
            d1 = .5*H@(A@H@(2*D-np.eye(len(D)))-H@(2*D-np.eye(len(D)))@A)
            Z = np.eye(len(D))-D
            _, s, H0 = np.linalg.svd(np.vstack((Z, H+np.eye(len(D)))))
            v = H0[s<1.e-9].conj().T
            self.assertGreaterEqual(v.shape[1], 2)
            close(v.conj().T@d1@v)


if __name__ == "__main__":
    main()
