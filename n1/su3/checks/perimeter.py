"""SU(3) frame completion, complexified reversal and subtracted spectral signs."""
import numpy as np
from finite import eye, su3, close
rng = np.random.default_rng(741)


def frame(v):
    left, _, right = np.linalg.svd(v)
    p = left @ right
    return p * np.exp(-np.log(np.linalg.det(p)) / 3)


def continued_entry(x, reverse=False):
    z = x.reshape((2, 3, 3))
    return (z[0] - 1j*z[1]).T if reverse else z[0] + 1j*z[1]


for _ in range(50):
    u, h, k = [su3(2) for _ in range(3)]
    v = sum(u @ su3(.02) for _ in range(8)) / 8
    p = frame(v)
    close(p.conj().T @ p, eye(3))
    close(np.linalg.det(p), 1)
    close(frame(h @ v @ k), h @ p @ k)
    coords = np.stack((u.real, u.imag)).reshape(-1)
    delta = rng.normal(size=18) + 1j*rng.normal(size=18)
    close(continued_entry(coords, True), u.conj().T)
    for rev in (True, False):
        close(continued_entry(coords + delta, rev),
              continued_entry(coords, rev) + continued_entry(delta, rev))
        for e in eye(18):
            assert np.linalg.norm(continued_entry(e, rev), 2) == 1

u = np.linspace(0, 1, 4097)
for rho in np.geomspace(1e-14, 1, 30):
    assert np.max(np.log1p(-(1-rho)*u)+u+u**2/2) <= 2*rho + 1e-15
    b = rho / (.3 + rho)
    close(1 - (1-b) - b*(1-b), b*b)
    close(b - b*(1-b)*(1+b), b**3)

print("18 real link directions, complex reversal, polar determinant and subtracted log OK")
