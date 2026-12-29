"""Optional complex paired test of the inverse observation in comparison §3."""
import os
from itertools import product

for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np


def check(ok, why):
    if not ok:
        raise ValueError(why)


def pair(v):
    a = v.conj().copy()
    a[0::2], a[1::2] = -v[1::2].conj(), v[0::2].conj()
    return a


def unitary(n, rng):
    a = np.zeros((2*n, 2*n), dtype=complex)
    for i in range(n):
        v = rng.normal(size=2*n) + 1j * rng.normal(size=2*n)
        U = a[:, :2*i]
        for _ in range(2):
            v -= U @ (U.conj().T @ v)
        v /= np.linalg.norm(v)
        a[:, 2*i], a[:, 2*i+1] = v, pair(v)
    np.testing.assert_allclose(a.conj().T @ a, np.eye(2*n), atol=1e-12)
    return a


def price(z):
    return float(np.linalg.norm(z, ord=2)) if z.size else 0.0


def trials(rng, kp, km, r, decay):
    m, n = kp+r, km+r
    if not m or not n:
        return 0, 0
    sp = 10**np.linspace(0, -decay, m)
    sm = 10**np.linspace(0, -decay, n)
    reg = np.r_[sm[:-1], 1]
    P = unitary(m, rng).conj().T
    R = unitary(n, rng).conj().T
    V = np.repeat(reg, 2)[:, None] * R
    J = 1/reg.min()
    np.testing.assert_allclose(price(np.linalg.inv(V)), J, rtol=1e-10)
    z = np.repeat(2**np.arange(1, r+1), 2)
    M = float(np.prod(z, dtype=float))
    f = unitary(m, rng).conj().T[:2]
    high = rng.normal(size=2*n) + 1j * rng.normal(size=2*n)
    high[-2:] = 0  # the microscopic replacement has no high component
    H = np.vstack([high, pair(high)]) * 1.e-3
    T = np.linalg.solve(V, H.T).T
    err = np.zeros_like(f)
    err[:, 2*kp:] = T[:, 2*km:] / z
    E = price(H) * J / min(z) if r else 0.0
    check(price(err) <= E+1.e-10, "restored error")
    Rm = np.prod(sm[:-1])**2
    Dp = np.prod(sp)**2
    tests = []
    positive = 0
    for i in range(m):
        U = np.repeat(sp, 2)[:, None]*P
        U[2*i:2*i+2] = f
        C = (U[:, 2*kp:] * z) @ V[:, 2*km:].T
        C[2*i:2*i+2] += H
        aug = np.block([[C, U[:, :2*kp]], [V[:, :2*km].T, np.zeros((2*km, 2*kp))]])
        sign, logdet = np.linalg.slogdet(aug)
        check(abs(sign-1) < 1.e-6, "orientation")
        U[2*i:2*i+2] += err
        sign2, small = np.linalg.slogdet(U)
        expected = np.log(M*Rm) + small
        check(abs(sign2-1) < 1.e-7 and abs(logdet-expected) < 1.e-6, "inverse border")
        a = np.linalg.norm(f[0] @ P[2*i:2*i+2].conj().T)
        reading = np.exp(logdet)
        lower = M * Rm * Dp * (max(a-E, 0) / sp[i])**2
        check(reading >= lower * (1-1.e-6), "measured lower bound")
        positive += int(lower > 0)
        tests.append(reading)
    check(M*Dp*Rm <= (2*sum(tests)+2*m*M*Dp*Rm*E**2)*(1+1.e-6), "response")
    return len(tests), positive


if __name__ == "__main__":
    gen = np.random.default_rng(126077)
    total = positive = 0
    for args in product(range(4), range(4), range(5), (0, 1, 3, 5)):
        n, k = trials(gen, *args)
        total += n
        positive += k
    print(f"PASS {total} paired numerical borders ({positive} positive lower bounds)")
