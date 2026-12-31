"""Finite noncommuting transfer matrices and a redundant null coordinate."""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np


def close(x, y, reason):
    if np.max(abs(x-y)) > 2.e-11*max(1., np.max(abs(y))):
        raise SystemExit("FAIL " + reason)


def star(mark):
    a, h = mark
    return a.conj().T, h.conjugate()


def alternative(mark):
    a, h = mark
    # Antilinear. The square is the identity only modulo the invisible coordinate.
    return a.conj().T, 2*h.conjugate()+1j*a[0, 2].conjugate()


def bra(w, adj):
    return [(-s, adj(a)) for s, a in reversed(w)]


def pushed(w, t):
    return [(s+t, a) for s, a in w]


def transfer(t):
    if t < 0:
        raise SystemExit("FAIL time ordering")
    return np.diag(np.exp(-t*np.array([0., .5, 1.5, 3.])))


def val(w):
    a = np.eye(4)
    for i, (s, (b, _)) in enumerate(w):
        if i:
            a = a @ transfer(s-w[i-1][0])
        a = a @ b
    return a[0, 0]


def main():
    rng = np.random.default_rng(2312185)
    def mark():
        a, b = rng.normal(size=(2, 4, 4))
        return (a+1j*b)/3, complex(*rng.normal(size=2))
    words = [[(i+.5, mark()) for i in range(k)] for k in range(6) for _ in range(3)]
    null = np.zeros((4, 4), complex), 1.+2j
    close(alternative(null)[0], null[0], "null descent")
    visible = altered = 0
    for w in words:
        close(val(bra(w, alternative)), val(w).conjugate(), "reality")
        for j, (t, a) in enumerate(w):
            close(val(w[:j]+[(t, alternative(null))]+w[j+1:]), 0., "null in any slot")
            twice = alternative(alternative(a))
            close(twice[0], a[0], "quotient involution")
            altered += int(abs(twice[1]-a[1]) > 1.e-8)
            if abs(val(bra(w, lambda z: z))-val(w).conjugate()) > 1.e-7:
                visible += 1
    n = len(words)
    matrix = lambda adj, t: np.array([[val(bra(x, adj)+pushed(y, t)) for y in words]
                                     for x in words])
    g = matrix(star, 0.)
    close(g, g.conj().T, "Hermiticity")
    close(g, matrix(alternative, 0.), "representative")
    if np.linalg.eigvalsh(g).min() < -2.e-11:
        raise SystemExit("FAIL Gram spectrum")
    for _ in range(32):
        c = rng.normal(size=n)+1j*rng.normal(size=n)
        v = c.conj()@g@c
        if v.real < -1.e-11 or abs(v.imag) > 1.e-11:
            raise SystemExit("FAIL form")
    times = [0., .001, .5, 1., 3., 7., 40., 400., 2000.]
    major = np.sqrt(np.abs(g.diagonal().real))
    for t in times:
        z = matrix(alternative, t)
        close(z, matrix(star, t), "shifted representative")
        if (abs(z) > np.outer(major, major)+1.e-10).any():
            raise SystemExit("FAIL mixed time bound")
    if not altered or not visible:
        raise SystemExit("FAIL involution or wrong-adjoint controls")
    print(f"PASS {altered} altered squares, {n} words, {n*n*len(times)} shifted pairs, "
          f"{visible} visible controls")


if __name__ == "__main__":
    main()
