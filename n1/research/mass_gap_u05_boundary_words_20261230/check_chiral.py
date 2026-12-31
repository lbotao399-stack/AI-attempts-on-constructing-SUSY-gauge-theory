"""Check the normalization of the chiral test independently on a 2^4 AP torus."""

import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

from itertools import product
from pathlib import Path
import runpy
import numpy as np

model = runpy.run_path(str(Path(__file__).with_name("check_interface.py")))
link, move, flip = (model[k] for k in ("link", "move", "flip"))
require = model["require"]
N = 2
SITES = list(product(range(N), repeat=4))
INDEX = {x: i for i, x in enumerate(SITES)}
S = np.kron(np.eye(2), [[0., 1.], [-1., 0.]])
CHI = model["CHI"]
G = np.kron(np.eye(N**4), np.kron(CHI, np.eye(3)))
C = np.kron(np.eye(N**4), np.kron(-S @ CHI, np.eye(3)))
I = np.eye(len(C))
A = .13


def close(x, y, label):
    require(np.allclose(x, y, atol=2e-9, rtol=3e-10), label)


def pf(a):
    # Complete elimination in two-index pivots with simultaneous row and
    # column swaps. No square-root branch and no determinant normalization.
    out = 1.
    a = a.copy()
    while len(a):
        j = 1 + np.argmax(abs(a[0, 1:]))
        if j != 1:
            a[:, [1, j]] = a[:, [j, 1]]
            a[[1, j]] = a[[j, 1]]
            out = -out
        p = a[0, 1]
        if p == 0:
            return 0.
        r = np.outer(a[0, 2:], a[1, 2:])
        a = a[2:, 2:] - (r-r.T)/p
        out *= p
    return out


def make_d(u):
    x = 3*I.astype(complex)
    for mu, gamma in enumerate(model["GAMMA"]):
        shift = np.zeros_like(x)
        links = model["adj"](np.array([u(y, mu) for y in SITES]))
        for j, y in enumerate(SITES):
            k = INDEX[move(N, y, mu, 1)]
            block = np.kron(np.eye(4), links[j])
            shift[j*12:j*12+12, k*12:k*12+12] = -block if y[mu] == N-1 else block
        gm = np.kron(np.eye(N**4), np.kron(gamma, np.eye(3)))
        x += (gm @ (shift-shift.conj().T) - (shift+shift.conj().T))/2
    h = G @ x
    close(h, h.conj().T, "Hermitian Wilson kernel")
    val, vec = np.linalg.eigh(h)
    require(min(abs(val)) > .5 and max(abs(val)) < 7.5, "Wilson gap")
    d = (I+G @ ((vec*np.sign(val)) @ vec.conj().T))/2
    close((C @ d).T, -C @ d, "skew")
    close(d.conj().T @ d, (d+d.conj().T)/2, "circle")
    return d


def site_contact(kernel, vac, inv):
    # Independent two-letter source in lex site, spin, color order. Sum the
    # six plus-chirality rows of the first site, counting each pair twice.
    z = 0.
    for i in range(6):
        j = np.flatnonzero(C[i])[0]
        sub = np.delete(np.delete(kernel, [i, j], 0), [i, j], 1)
        minor = (-1)**(int(i+j)-1) * (1 if i < j else -1) * pf(sub)
        ordered = C[i, j] * (minor-C[i, j]*vac) / vac
        close(ordered, inv[i, i]-1, "contact sign")
        z += ordered
    close(z, (inv-I).diagonal()[:6].sum(), "chiral pair at site")


def observables(d, m, direct=False):
    dm = d + m*(I-d)
    inv = np.linalg.inv(dm)
    kernel = C @ dm
    v = pf(kernel)
    require(v.real > 0, "vacuum orientation")
    close(v/v.real, 1., "real vacuum")
    close(v**2/np.linalg.det(dm), 1., "Pfaffian determinant")
    lam = np.linalg.eigvalsh(d.conj().T @ d)
    factor = lam+m*m*(1-lam)
    close(4*np.log(abs(v)), np.log(factor).sum(), "fourth power")
    count = m*np.trace((I-d) @ inv).real
    share = m*m*(1-lam)/factor
    close(count, share.sum(), "spectral count")
    lost = 1-pf(C @ d).real/v.real
    require(lost-1e-10 <= count <= 4*len(I)*lost+1e-10, "loss comparison")
    if direct:
        site_contact(kernel, v, inv)
    pair = (inv-I).diagonal().real.reshape(-1, 12)
    plus = pair[:, :6].sum(axis=1).mean()/(2*A**3)
    minus = pair[:, 6:].sum(axis=1).mean()/(2*A**3)
    return v.real, count, plus, minus


def run():
    close(pf(C), 1., "vacuum at mass one")
    def u(x, mu):
        return link(N, x, mu)

    def reflected(x, mu):
        y = flip(N, x, 1)
        return u(move(N, y, 1, -1), 1).conj().T if mu == 1 else u(y, mu)

    # A finite test of the identities with a translation and reflection
    # average. This tiny test orbit is not a sampling of the physical sea.
    ds = [make_d(u), make_d(reflected)]
    base = sum(pf(C @ d).real for d in ds)
    prev = base
    for m in (.01, .08, .19, .25):
        out = np.array([observables(d, m, direct=m == .19) for d in ds])
        close(out[0], out[1, [0, 1, 3, 2]], "chirality exchange")
        z = out[:, 0].sum()
        big = sum(pf(C @ (d+4*m*(I-d))).real for d in ds)
        require(1-1e-10 <= z/prev and 2*z <= (base+big)*(1+1e-10), "partition chord")
        prev = z
        count, plus, minus = out[:, 0] @ out[:, 1:] / z
        close(plus, minus, "reflection average")
        close(A*(1-m)*count, 4*(N*A)**4*m*plus, "physical normalization")
        require(abs(A*(1-m)*count-4*(N*A)**4*m*(plus+3/A**3)) > .01,
                "missing contact would be undetected")
    print("PASS AP chiral pair, oriented minors, mass trace, vacuum chord and contact control")


if __name__ == "__main__":
    run()
