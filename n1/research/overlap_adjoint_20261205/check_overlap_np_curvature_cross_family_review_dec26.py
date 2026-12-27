"""Independent finite check of the free constants in the leading ratio kappa / r_A.

It recomputes the free two-point functions, signs and the weighted trace integral from the
Clifford algebra and position-space propagators. It tests no interacting estimate.
"""
import itertools
import numpy as np

COUNT = 0
PI = np.pi


def ok(cond, text):
    global COUNT
    if not cond:
        raise SystemExit("FAIL: " + text)
    COUNT += 1


def close(a, b, text, tol=1e-9):
    ok(np.max(np.abs(np.asarray(a) - np.asarray(b))) <= tol, text)


Z, ONE = np.zeros((2, 2)), np.eye(2)
SIG = [np.array(m, complex) for m in ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]])]
G = [np.block([[Z, -1j * a], [1j * a, Z]]) for a in SIG] + [np.block([[Z, ONE], [ONE, Z]]).astype(complex)]
J = np.array([[0, 1], [-1, 0]])
C = np.block([[-J, Z], [Z, J]]).astype(complex)
CI = np.linalg.inv(C)
PLANES = list(itertools.combinations(range(4), 2))
FM = np.array([G[a] @ G[b] @ CI for a, b in PLANES])  # f = sum over planes FM[p] F_p
T = np.array([G[m] @ CI for m in range(4)])


def hess(x):  # second derivatives of 1/x^2
    r2 = x @ x
    return 8 * np.outer(x, x) / r2 ** 3 - 2 * np.eye(4) / r2 ** 2


def curl2(h):
    g = np.zeros((6, 6))
    for i, (a, b) in enumerate(PLANES):
        for j, (c, d) in enumerate(PLANES):
            g[i, j] = -(h[a, c] * (b == d) - h[a, d] * (b == c) - h[b, c] * (a == d) + h[b, d] * (a == c))
    return g


def raw(x):  # raw curvature, V has covariance 1/(pi^2 x^2)
    return curl2(hess(x)) / PI ** 2


def gluino(x):
    return -sum(x[m] * G[m] for m in range(4)) @ CI / (PI ** 2 * (x @ x) ** 2)


def dgluino(x, m):
    r2 = x @ x
    sl = sum(x[n] * G[n] for n in range(4))
    return -(G[m] / r2 ** 2 - 4 * x[m] * sl / r2 ** 3) @ CI / PI ** 2


def test_algebra():
    for m in range(4):
        close(G[m].T, -C @ G[m] @ CI, "charge matrix")
        for n in range(4):
            close(G[m] @ G[n] + G[n] @ G[m], 2 * (m == n) * np.eye(4), "Clifford")
    eps = CI
    tt = np.einsum("mab,mcd->abcd", T[:, :2, 2:], T[:, :2, 2:])
    close(tt, -2 * np.einsum("ac,bd->abcd", eps[:2, :2], eps[2:, 2:]), "completeness (3) of Algebra")
    ok(eps[0, 1] == 1 and eps[2, 3] == -1, "lower epsilon")


def test_free_action():
    # q_a X_b = f_ab/2 and q_a F_mn = -(d_m gamma_n X - d_n gamma_m X)_a, a_Q = 1
    rng = np.random.default_rng(5)
    for _ in range(4):
        x = rng.normal(size=4)
        for i, (m, n) in enumerate(PLANES):
            lhs = -(G[n] @ dgluino(x, m) - G[m] @ dgluino(x, n))
            rhs = 0.5 * np.einsum("p,pab->ab", raw(x)[i], FM)
            close(lhs[:2, :2] + rhs[:2, :2], 0, "Ward identity of the letters")
    # current: S_{b bd a} = sum_m t^m_{b bd} (gamma(F) gamma_m X)_a = 2 f_ab X_bd, so J = S/4 = f X/2
    s = np.einsum("mbd,pac,mce->pbdae", T[:, :2, 2:], np.array([(G[a] @ G[b])[:2, :2] for a, b in PLANES]), np.array(G)[:, :2, 2:])
    close(s, 2 * np.einsum("pab,de->pbdae", FM[:, :2, :2], ONE), "sign of the free current")


def test_scalar_descendant():
    # barF = -2 qbar_1 qbar_2 barphi, barphi = m X_1.X_2 (dotted), qbar_i X_j = f_ij/2
    q = np.zeros((6, 6), complex)
    for i in range(6):
        for j in range(6):
            a, b = FM[i][2:, 2:], FM[j][2:, 2:]
            q[i, j] = (a[0, 0] * b[1, 1] + b[0, 0] * a[1, 1]) / 2 - a[0, 1] * b[0, 1]
    star = np.zeros((6, 6))
    for (i, j, s) in ((0, 5, 1), (1, 4, -1), (2, 3, 1)):
        star[i, j] = star[j, i] = s
    dual = (np.eye(6) + star) / 2
    close(q, 2 * dual, "determinant is twice the dual part of the raw square")
    close(FM[:, :2, :2].transpose(1, 2, 0) @ dual, 0, "plus block has the other duality")
    # -2 * (1/4) * (-det) = det/2; raw = 2 canonical; Theta = -r barF/2; ordered planes = 2 * planes
    bar_f = -2 * 0.25 * (-1) * 4 * q
    close(-0.5 * bar_f, -1 * 2 * dual, "trace coefficient -r m")


def two_r(x, a, ad, b, bd):  # <X_a.X_ad(x) X_b.X_bd(0)>
    w = gluino(x)
    return 3 * (w[a, 2 + bd] * w[2 + ad, b] - w[a, b] * w[2 + ad, 2 + bd])


def test_derivative_r():
    up = np.linalg.inv(CI[2:, 2:])
    ok(up[0, 1].real == 1, "upper epsilon")
    x = np.array([0, 0, 0, 1.0])
    tot, h = 0, 1e-3
    for m in range(4):
        e = np.eye(4)[m]
        for ad in range(2):
            for bd in range(2):
                d = sum(c * two_r(x + k * h * e, 0, ad, 1, 1) for k, c in ((-2, 1), (-1, -8), (1, 8), (2, -1))) / (12 * h)
                tot += up[ad, bd] * T[m][0, 2 + bd] * d
    close(tot * PI ** 4, -12, "derivative of R against R", 1e-6)


def test_rotation():
    # rotation field u with u_nu = om[nu, m] z_m, om_34 = -2, om_43 = 2: u.d W + s W + W s^T = 0
    s = G[2] @ G[3]
    om = np.zeros((4, 4))
    om[2, 3], om[3, 2] = -2, 2
    for x in (np.array([0, 0, 0, 1.0]), np.array([0.3, -0.4, 0.9, 0.2])):
        u = om @ x
        w = gluino(x)
        close(sum(u[m] * dgluino(x, m) for m in range(4)) + s @ w + w @ s.T, 0, "spin part of the rotation")
    sk, sj = 3 * s[0, 0], 2 * s[1, 1] + s[3, 3]
    close((sk - sj) / 2, -2j, "conformal differential is -2 i r")


def born(n):
    # int d^4z z_3 A <F(x)F(z)><F(z)F(0)> B, canonical fields, x = e_4; prolate coordinates, r1 r2 is the Jacobian
    a, b = FM[:, 0, 0], FM[:, 1, 1]
    mu, wm = np.polynomial.legendre.leggauss(n)
    u = (mu + 1) / 2
    mu, wm = 14 * u ** 3, wm * 21 * u ** 2  # graded towards the two end points
    nu, wn = np.polynomial.legendre.leggauss(n)
    u = (nu + 1) / 2
    nu, wn = PI * u ** 3 * (10 - 15 * u + 6 * u * u), wn * PI * 15 * (u * (1 - u)) ** 2
    ct, wt = np.polynomial.legendre.leggauss(6)
    ph = 2 * PI * np.arange(12) / 12
    tot, same = 0, 0
    star = np.zeros((6, 6))
    for (i, j, s) in ((0, 5, 1), (1, 4, -1), (2, 3, 1)):
        star[i, j] = star[j, i] = s
    x = np.array([0, 0, 0, 1.0])
    # the integrand is a polynomial on the sphere of the three axes: use linear algebra once per (mu, nu)
    dirs = [(np.array([np.sqrt(1 - c * c) * np.cos(p), np.sqrt(1 - c * c) * np.sin(p), c]), w * 2 * PI / 12) for c, w in zip(ct, wt) for p in ph]
    m, v = np.meshgrid(mu, nu, indexing="ij")
    ww = np.outer(wm, wn)
    t, rho = 0.5 + 0.5 * np.cosh(m) * np.cos(v), 0.5 * np.sinh(m) * np.sin(v)
    jac = 0.25 * (np.sinh(m) ** 2 + np.sin(v) ** 2) * rho ** 2 * ww
    for d, wd in dirs:
        z = np.stack([rho * d[0], rho * d[1], rho * d[2], t], -1)
        gs = []
        for y in (x - z, z):
            r2 = np.sum(y * y, -1)
            h = 8 * np.einsum("...i,...j->...ij", y, y) / r2[..., None, None] ** 3 - 2 * np.eye(4) / r2[..., None, None] ** 2
            g = np.zeros(r2.shape + (6, 6))
            for i, (p, q) in enumerate(PLANES):
                for j, (c, e) in enumerate(PLANES):
                    g[..., i, j] = -(h[..., p, c] * (q == e) - h[..., p, e] * (q == c) - h[..., q, c] * (p == e) + h[..., q, e] * (p == c))
            gs.append(g / (4 * PI ** 2))
        left, right = np.einsum("i,...ij->...j", a, gs[0]), np.einsum("...jk,k->...j", gs[1], b)
        tot += wd * np.sum(jac * z[..., 2] * np.sum(left * right, -1))
        same += wd * np.sum(jac * z[..., 2] * np.sum((left @ ((np.eye(6) - star) / 2)) * right, -1))
    return tot, same


def test_born():
    val, same = born(60)
    close(val * PI ** 2, -1j, "weighted curvature integral", 1e-6)
    close(same, 0, "the same duality does not contribute", 1e-9)
    close(born(44)[0], val, "quadrature", 1e-6)
    w = gluino(np.array([0, 0, 0, 1.0]))[0, 3]
    close(w * PI ** 2, 1, "gluino propagator")
    # raw = 2 canonical at both ends, two contractions, ordered planes, three colors, J = f X / 2
    moment = val * 4 * 2 * 2 * 3 * 0.5 * w
    close(moment * PI ** 4, -24j, "weighted trace moment", 1e-4)
    ckj = 2 * moment / (-2j)  # sigma = 2 z_3
    v = -ckj * PI ** 4 / (3 * -12)  # C_KJ = -3 v D_R, in units of c_T k
    close(v, 2 / 3, "v", 1e-5)
    # c_T = -r m, u o = k/2, kappa = 4 v/u
    close(4 * v * (-1) / 0.5, -16 / 3, "kappa / r = -16/3 o m", 1e-4)


def test_tensors():
    # nilpotence: q_- K_+++ - q_+ K_-++ = 4 v eps_-+ U_++, and q_- K_+++ has 3 v eps_-+ U_++
    e = CI[:2, :2].real

    def k(a, b, c, d):  # coefficients of the U tensors
        out = {}
        for (x, y, z) in ((b, c, d), (c, b, d), (d, b, c)):
            key = tuple(sorted((y, z)))
            out[key] = out.get(key, 0) + e[a, x]
        return out
    ok(k(1, 0, 0, 0)[(0, 0)] == -3, "three terms")
    ok(k(1, 0, 0, 0)[(0, 0)] - k(0, 1, 0, 0)[(0, 0)] == -4, "four terms")


if __name__ == "__main__":
    for t in (test_algebra, test_free_action, test_scalar_descendant, test_derivative_r, test_rotation, test_born, test_tensors):
        c = COUNT
        t()
        print("%-24s %4d comparisons" % (t.__name__[5:], COUNT - c))
    print("PASS", COUNT)
