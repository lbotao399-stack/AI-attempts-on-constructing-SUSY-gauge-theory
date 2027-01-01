"""Four-AP thermal swap on ordinary and ordered Majorana words.

The Wilson/overlap Fourier construction follows the preceding MassBridge check_ap.py.
Here the test is in position space on words extending to both ends of a period.
The four backgrounds are probes, without a Haar approximation.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

from itertools import product
import numpy as np


def require(p, why):
    if not p:
        raise SystemExit("FAIL " + why)


def compare(x, y, why, tol=5e-11):
    require(np.max(np.abs(x-y)) <= tol*max(1., np.max(np.abs(y))), why)


N = 4
V = N**4
E = np.eye(12)
P = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
GAMMA = [np.kron(P[1], b) for b in P] + [np.kron(P[0], np.eye(2))]
G = np.kron(P[2], np.eye(6))
C = np.kron(np.kron(-P[2], 1j*P[1]), np.eye(3))
MOM = np.array(list(product(range(N), repeat=4)))
PHASE = np.exp(1j*(2*MOM+1)*np.pi/N)
OPPOSITE = np.ravel_multi_index((N-1-MOM).T, (N,)*4)


def rotation(axis, angle):
    return np.cos(angle)*np.eye(2)+1j*np.sin(angle)*P[axis]


def wilson(case):
    base = rotation(2, np.pi/(2*N)) if case in (1, 3) else np.eye(2)
    links = [base @ rotation(mu % 3, .00062*(1+mu/9) if case >= 2 else 0.)
             for mu in range(4)]
    plaquettes = [2-np.trace(a@b@a.conj().T@b.conj().T).real for a in links for b in links]
    require(240**2*max(plaquettes) < 1., "plaquette admission")
    if case >= 2:
        require(max(plaquettes) > 1e-13, "noncommuting links")
    w = np.broadcast_to(3*E, (V, 12, 12)).astype(complex)
    for mu, a in enumerate(links):
        compare(np.linalg.det(a), 1., "SU(2) determinant")
        compare(a.conj().T@a, np.eye(2), "SU(2) norm")
        r = np.array([[np.trace(b@a@q@a.conj().T).real/2 for q in P] for b in P])
        compare(r.T@r, np.eye(3), "adjoint norm")
        compare(np.linalg.det(r), 1., "adjoint orientation")
        t = PHASE[:, mu, None, None]*r
        w += np.kron(GAMMA[mu]-np.eye(4), t)/2
        w -= np.kron(GAMMA[mu]+np.eye(4), t.conj().transpose(0, 2, 1))/2
    h = G@w
    compare(h, h.conj().transpose(0, 2, 1), "Hermitian Wilson symbol")
    e, q = np.linalg.eigh(h)
    require(.5 < np.min(abs(e)) and np.max(abs(e)) < 7.5, "spectral enclosure")
    return e, q


def dirac(q, sign):
    return (E + G@((q*sign[:, None, :])@q.conj().transpose(0, 2, 1)))/2


def skew(a):
    return np.max(np.abs(a+a[OPPOSITE].transpose(0, 2, 1)))


def mass(d, m):
    b = m*E+(1-m)*d
    require(skew(C@b) < 1e-11, "charge skewness pairs opposite AP momenta")
    return b



from functools import lru_cache


def pairings(a):
    """Coefficient of the top exterior form in exp(sum_{i<j} a_ij e_i e_j)."""
    if not len(a):
        return 1
    if len(a) % 2:
        return 0
    ans = 0j
    for j in range(1, len(a)):
        rest = np.delete(np.arange(1, len(a)), j - 1)
        ans += (-1)**(j+1) * a[0, j] * pairings(a[np.ix_(rest, rest)])
    return ans


def run(case, m, rng):
    e, q = wilson(case)
    b = mass(dirac(q, np.sign(e)), m)
    if not m:
        require(np.linalg.svd(b, compute_uv=False).min() > 1.e-6, "massless sample")
    p = np.linalg.inv(b) @ C
    require(skew(p) < 2.e-9, "momentum reversal")
    total = bad = 0
    error = 0.
    for subtract in (False, True):
        kernel = p-C if subtract else p

        @lru_cache(None)
        def fourier(delta):
            return (np.prod(PHASE**np.array(delta), axis=1)[:, None, None]*kernel).mean(0)

        def wick(w):
            a = np.zeros((len(w), len(w)), complex)
            for j, (x, r) in enumerate(w):
                for l, (y, s) in enumerate(w):
                    a[j, l] = fourier(tuple(x-y))[r, s]
            compare(a, -a.T, "skew position kernel", 3e-10)
            z = pairings(a)
            compare(z*z, np.linalg.det(a), "Pfaffian square", 3e-9)
            return z

        def slots(k, upper):
            w = []
            for _ in range(k):
                x = rng.integers(N, size=4)
                x[3] = x[3]//2 + (N//2 if upper else 0)
                w.append((x, rng.integers(12)))
            return w

        for a, h in ((1, 1), (1, 3), (2, 2), (3, 3), (4, 2), (3, 2)):
            for _ in range(7):
                x, y = slots(a, True), slots(h, False)
                u = [(r-[0, 0, 0, N//2], i) for r, i in x]
                v = [(r+[0, 0, 0, N//2], i) for r, i in y]
                target, moved = wick(y+x), wick(u+v)
                compare(moved, target, "opposite half-period moves", 7e-10)
                error = max(error, abs(target-moved))
                total += 1
                if a % 2 and h % 2 and abs(wick(x+y)-moved) > 1.e-8:
                    bad += 1
    return total, bad, error


def main():
    rng = np.random.default_rng(190531)
    compare(PHASE**N, -1., "four antiperiodic directions")
    compare(PHASE[OPPOSITE], PHASE.conj(), "opposite frequencies")
    total = bad = 0
    worst = 0.
    for case, m in ((0, 0.), (1, .04), (2, 0.), (3, .04)):
        t, b, e = run(case, m, rng)
        total += t
        bad += b
        worst = max(worst, e)
    require(bad > 10, "controls distinguish wrong block order")
    print(f"PASS four backgrounds, {total} swaps, {bad} wrong orders detected, "
          f"max absolute error {worst:.3g}")


if __name__ == "__main__":
    main()
