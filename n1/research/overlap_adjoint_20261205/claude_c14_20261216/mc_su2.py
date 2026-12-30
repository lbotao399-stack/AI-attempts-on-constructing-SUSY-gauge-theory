"""Pure SU(2) Wilson gauge theory, 8^4 periodic, Kennedy-Pendleton heat bath + over-relaxation.
Weight prod_p exp((beta/2) Tr U_p). Quaternion storage U[mu, c, x0,x1,x2,x3], U = c0 + i c.sigma.
Measures W(d) = < 1 - 1/2 Tr U(d x d) > averaged over sites and 6 planes, d = 1..4,
and tail fractions of X_d(y) = beta (1 - 1/2 Tr U(d x d)(y)) / d.
Usage: python mc_su2.py beta ntherm nmeas seed
"""
import sys, time
import numpy as np

N = 8
L = (N, N, N, N)

def qmul(a, b):
    a0, a1, a2, a3 = a[0], a[1], a[2], a[3]
    b0, b1, b2, b3 = b[0], b[1], b[2], b[3]
    # (a0 + i a.s)(b0 + i b.s) = a0b0 - a.b + i(a0 b + b0 a - a x b).s
    return np.stack([a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
                     a0 * b1 + b0 * a1 - (a2 * b3 - a3 * b2),
                     a0 * b2 + b0 * a2 - (a3 * b1 - a1 * b3),
                     a0 * b3 + b0 * a3 - (a1 * b2 - a2 * b1)])

def qdag(a):
    return np.stack([a[0], -a[1], -a[2], -a[3]])

def sh(a, mu, s):
    # field at x + s*mu  (a has leading component axis)
    return np.roll(a, -s, axis=1 + mu)

def staple(U, mu):
    S = np.zeros((4,) + L)
    for nu in range(4):
        if nu == mu:
            continue
        # U_nu(x+mu) U_mu(x+nu)^dag U_nu(x)^dag
        up = qmul(qmul(sh(U[nu], mu, 1), qdag(sh(U[mu], nu, 1))), qdag(U[nu]))
        # U_nu(x+mu-nu)^dag U_mu(x-nu)^dag U_nu(x-nu)
        Unm = sh(U[nu], nu, -1)
        dn = qmul(qmul(qdag(sh(Unm, mu, 1)), qdag(sh(U[mu], nu, -1))), Unm)
        S += up + dn
    return S

def parity_mask():
    g = np.indices(L).sum(axis=0) % 2
    return g == 0, g == 1

EVEN, ODD = parity_mask()

def heatbath_dir(U, mu, beta, rng, mask):
    A = staple(U, mu)[:, mask]          # (4, n)
    k = np.sqrt((A ** 2).sum(axis=0))
    V = A / k                            # unit quaternion
    alpha = beta * k                     # density sqrt(1-x0^2) exp(alpha x0)
    n = k.size
    x0 = np.empty(n)
    todo = np.arange(n)
    while todo.size:
        r1 = 1 - rng.random(todo.size)
        r2 = rng.random(todo.size)
        r3 = 1 - rng.random(todo.size)
        r4 = rng.random(todo.size)
        lam2 = -(np.log(r1) + np.cos(2 * np.pi * r2) ** 2 * np.log(r3)) / (2 * alpha[todo])
        acc = r4 ** 2 <= 1 - lam2
        x0[todo[acc]] = 1 - 2 * lam2[acc]
        todo = todo[~acc]
    r = np.sqrt(np.clip(1 - x0 ** 2, 0, None))
    ct = 2 * rng.random(n) - 1
    ph = 2 * np.pi * rng.random(n)
    st = np.sqrt(1 - ct ** 2)
    X = np.stack([x0, r * st * np.cos(ph), r * st * np.sin(ph), r * ct])
    # weight exp((beta/2) Tr(U A)) = exp(beta k x0) with X = U V  -> U = X V^dag
    Unew = qmul(X, qdag(V))
    Unew /= np.sqrt((Unew ** 2).sum(axis=0))
    U[mu][:, mask] = Unew

def overrelax_dir(U, mu, mask):
    A = staple(U, mu)[:, mask]
    V = A / np.sqrt((A ** 2).sum(axis=0))
    Uo = U[mu][:, mask]
    Vd = qdag(V)
    Unew = qmul(qmul(Vd, qdag(Uo)), Vd)
    Unew /= np.sqrt((Unew ** 2).sum(axis=0))
    U[mu][:, mask] = Unew

def sweep(U, beta, rng, nor=2):
    for mu in range(4):
        for m in (EVEN, ODD):
            heatbath_dir(U, mu, beta, rng, m)
    for _ in range(nor):
        for mu in range(4):
            for m in (EVEN, ODD):
                overrelax_dir(U, mu, m)

def line(U, mu, d):
    P = U[mu].copy()
    for a in range(1, d):
        P = qmul(P, sh(U[mu], mu, a))
    return P

def loops(U, dmax=4):
    """return array w[d-1] of site fields 1 - 1/2 Tr W(d x d) for all 6 planes: shape (dmax, 6, N^4)."""
    out = np.empty((dmax, 6) + L)
    for d in range(1, dmax + 1):
        Ls = [line(U, mu, d) for mu in range(4)]
        ip = 0
        for mu in range(4):
            for nu in range(mu + 1, 4):
                W = qmul(qmul(Ls[mu], sh(Ls[nu], mu, d)), qdag(qmul(Ls[nu], sh(Ls[mu], nu, d))))
                out[d - 1, ip] = 1 - W[0]
                ip += 1
    return out

def main():
    beta = float(sys.argv[1]); nth = int(sys.argv[2]); nme = int(sys.argv[3]); seed = int(sys.argv[4])
    rng = np.random.default_rng(seed)
    U = np.zeros((4, 4) + L); U[:, 0] = 1.0          # cold start
    t0 = time.time()
    for i in range(nth):
        sweep(U, beta, rng)
    lam = np.array([0.5, 1, 2, 3, 4, 6, 8])
    series = []
    tails = np.zeros((4, lam.size))
    xs_mom = np.zeros((4, 3))
    for i in range(nme):
        sweep(U, beta, rng)
        w = loops(U)
        series.append(w.mean(axis=(1, 2, 3, 4, 5)))
        for d in range(4):
            X = beta * w[d].ravel() / (d + 1)
            tails[d] += (X[:, None] > lam[None, :]).mean(axis=0)
            xs_mom[d] += [X.mean(), (X ** 2).mean(), X.max()]
    series = np.array(series)
    tails /= nme; xs_mom /= nme
    # binned errors
    nb = 10
    bs = series[: (nme // nb) * nb].reshape(nb, -1, 4).mean(axis=1)
    mean = series.mean(axis=0); err = bs.std(axis=0, ddof=1) / np.sqrt(nb)
    print(f"beta={beta} N={N} therm={nth} meas={nme} seed={seed} time={time.time()-t0:.1f}s")
    for d in range(4):
        print(f"d={d+1}  1-W = {mean[d]:.6e} +- {err[d]:.1e}   beta(1-W) = {beta*mean[d]:.5f} +- {beta*err[d]:.5f}   "
              f"<X>={xs_mom[d,0]:.4f} <X^2>={xs_mom[d,1]:.4f} <maxX>={xs_mom[d,2]:.2f}")
    print("tail fractions P(X_d > lam), lam =", lam.tolist())
    for d in range(4):
        print(f"d={d+1} " + " ".join(f"{t:.3e}" for t in tails[d]))
    np.save(f"mc_beta{beta:g}_series.npy", series)

if __name__ == '__main__':
    main()
