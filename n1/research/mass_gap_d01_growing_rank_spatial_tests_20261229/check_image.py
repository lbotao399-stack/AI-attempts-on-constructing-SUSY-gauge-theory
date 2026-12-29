"""Optional floating-point stress tests, kept separate from exact certificates."""
import os

for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

from itertools import product

import numpy as np


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def partner(x):
    v = np.empty_like(x)
    v[0::2] = -x[1::2].conj()
    v[1::2] = x[0::2].conj()
    return v


def paired_frame(rng, rows, n):
    # An orthonormal pair for each quaternionic column. Only matrices of
    # moderate size are used. Double reorthogonalization avoids drift.
    a = np.zeros((2*rows, 2*n), dtype=complex)
    for i in range(n):
        v = rng.normal(size=2*rows) + 1j * rng.normal(size=2*rows)
        old = a[:, :2*i]
        for _ in range(2):
            v -= old @ (old.conj().T @ v)
        v /= np.linalg.norm(v)
        a[:, 2*i], a[:, 2*i+1] = v, partner(v)
    np.testing.assert_allclose(a.conj().T @ a, np.eye(2*n), atol=1e-12)
    return a


def sv(m):
    return np.linalg.svd(m, compute_uv=False)


def test(rng, kp, km, r, extra, tied):
    # Singular values of Z=qX. Use a repeated value at the truncation
    # for the tie case. The omitted positive block is not projected out.
    q = 1 / 16
    n = r + extra
    N = n + r + kp + km + 5
    lp = paired_frame(rng, N, N)
    lm = paired_frame(rng, N, N)
    kp0, kp1 = lp[:, :2*kp], lp[:, 2*kp:2*(kp+n)]
    km0, km1 = lm[:, :2*km], lm[:, 2*km:2*(km+n)]
    left = np.eye(2*N, dtype=complex)[:2*(kp+r)]
    right = np.eye(2*N, dtype=complex)[-2*(km+r):]
    check(not np.any(left @ right.T), "supports intersect")
    leading = [2.e6 * 2**j for j in reversed(range(r))]
    other = list(rng.uniform(6, 23, size=extra))
    if tied:
        other[0] = leading[-1]
    prices = np.repeat(leading + other, 2)
    z0 = (kp1 * prices) @ km1.T
    h = min(N-kp-n, N-km-n)
    rem = (lp[:, -2*h:] * np.repeat(rng.uniform(0.1, 3, size=h), 2)) @ lm[:, -2*h:].T
    z = z0 + rem
    # Select on the short sign first. Then use the actual image on
    # the other sign. The physical columns are transposes, not adjoints.
    P = left @ np.hstack((kp0, kp1[:, :2*r]))
    sigma = sv(P)[-1]
    uf = np.linalg.qr(left @ kp0, mode="complete")[0][:, 2*kp:].conj().T @ left
    F = uf @ z0
    U, vals, Vh = np.linalg.svd(F, full_matrices=False)
    Q = Vh.T
    T = U * vals
    np.testing.assert_allclose(T @ Q.T, F, rtol=2e-10, atol=1e-7)
    np.testing.assert_allclose(km1 @ (km1.conj().T @ Q), Q, atol=2e-10)
    np.testing.assert_allclose(vals[0::2], vals[1::2], rtol=2e-10)
    check(np.all(vals >= sigma * prices[:2*r] * (1-1e-9)), "initial flag")
    old = np.linalg.norm(T @ Q.conj().T - F)
    check(old > 1e-3*np.linalg.norm(F), "unexercised transpose convention")
    R = right @ np.hstack((km0, Q))
    sigma = min(sigma, sv(R)[-1])
    vf = np.linalg.qr(right @ km0, mode="complete")[0][:, 2*km:].conj().T @ right
    free = uf @ z @ vf.T
    target = np.sqrt(prices[:2*r]**2 + q**2)
    np.testing.assert_allclose(free - T @ (vf @ Q).T, uf @ rem @ vf.T, atol=2e-7)
    check(sv(uf @ rem @ vf.T)[0] <= 4, "high cap")
    check(16 < sigma**2 * target[-1], ("threshold", sigma))
    check(np.all(sv(free) >= sigma**2 * target / 4), "free block")
    aug = np.block([[left @ z @ right.T, left @ kp0],
                    [(right @ km0).T, np.zeros((2*km, 2*kp))]])
    phase, logdet = np.linalg.slogdet(aug)
    check(abs(phase-1) < 1.e-8, ("orientation", phase))
    expected = (2*(kp+km)*np.log(sigma) + np.log((sigma**2 / 4)*target).sum())
    check(logdet >= expected, ("minor", logdet, expected))
    # Reconstruct the full determinant from the compulsory and free
    # factors. Singular values of the rectangular kernel blocks suffice.
    calc = (np.log(sv(left @ kp0)).sum() + np.log(sv(right @ km0)).sum()
            + np.log(sv(free)).sum())
    check(abs(calc-logdet) < 1e-7, ("rotation", calc, logdet))
    return n, np.linalg.norm(F - (uf @ kp1[:, :2*r] * prices[:2*r]) @ km1[:, :2*r].T)


if __name__ == "__main__":
    gen = np.random.default_rng(1312221)
    cases = ties = mixed = largest = 0
    for arg in product(range(3), range(3), (1, 2, 4), (1, 5, 21, 69), (False, True)):
        n, omitted = test(gen, *arg)
        check(omitted > 1e-4, "test lost the unwanted directions")
        largest = max(largest, n)
        mixed += int(arg[0] != arg[1])
        ties += int(arg[-1])
        cases += 1
    print(f"PASS {cases} numerical images, {ties} ties, {mixed} unbalanced kernels, "
          f"up to {largest} low pairs")
