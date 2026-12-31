"""Check ordering, the two reflection matrices and the mass on a two-site CAR sample.

Compare exterior minors with a left/right evolution. One color here is
a test of algebra conventions only. It supplies no gauge-theory estimate.
"""
from itertools import product
import os

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from scipy.linalg import expm
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import expm_multiply

TOL = 3e-10
I = np.eye(4)
F = np.eye(16, dtype=complex)
PARITY = np.diag([(-1)**b.bit_count() for b in range(16)])
CHI = np.diag([1, 1, -1, -1])
PAULI = [np.array(m, complex) for m in (
    [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]
)]
J = np.kron(np.eye(2), 1j * PAULI[1])
C = -J @ CHI
GAMMAS = [np.kron(PAULI[1], s) for s in PAULI] + [np.kron(PAULI[0], np.eye(2))]
START = F[0] + F[3] + F[12] + F[15]
ROLL = np.kron([[0, -1], [1, 0]], I)


def check(test, detail):
    if not test:
        raise RuntimeError(detail)


def creator(i):
    out = np.zeros_like(F)
    for s in range(16):
        if not s & (1 << i):
            out[s | (1 << i), s] = (-1)**((s % (1 << i)).bit_count())
    return out


RAISE = np.array([creator(i) for i in range(4)])
REMOVE = RAISE.conj().transpose(0, 2, 1)
MASS = RAISE[0] @ RAISE[1] - REMOVE[2] @ REMOVE[3]


def exterior(h, time):
    """Every final occupation gets all initial minors of the same degree."""
    transfer = expm(time * h)
    out = np.zeros((16, 16), complex)
    pairs = [(3 * p + 12 * q) for p, q in product((0, 1), repeat=2)]
    cols = [[j for j in range(8) if s >> j & 1] for s in
            [p + 16*q for p, q in product(pairs, repeat=2)]]
    for s in range(256):
        rows = [j for j in range(8) if s >> j & 1]
        out[s % 16, s // 16] = sum(np.linalg.det(transfer[np.ix_(rows, c)])
                                     for c in cols if len(rows) == len(c))
    return out


def lift(h):
    return sum(h[i, j] * RAISE[i] @ REMOVE[j] for i, j in product(range(4), repeat=2))


def scatter(projector):
    out = np.zeros((256, 256), complex)
    for v in projector.T:
        a = np.einsum("i,ijk->jk", v, RAISE)
        out += np.kron(a, a.conj()) + np.kron(a.conj().T, a.T)
    return out


def samples(seed):
    rng = np.random.default_rng(seed)

    def draw():
        return (rng.normal(size=4) + 1j*rng.normal(size=4)) / 2

    x, y, z, w = (draw() for _ in range(4))
    return [
        [(1, [])],
        [(1, [x])],
        [(-1j, [x, y]), (.17+.2j, [])],
        [(.6-.1j, [z, x, y]), (-.17j, [w])],
        [(.23, [w, z, y, x]), (.4j, [z, w]), (.7, [x])],
        [(1, [y, y])],
    ]


def rows(full, polys, theta=None, reverse=True, conjugate=True):
    def field(v):
        if theta is not None:
            v = v.conj() @ theta
        d = v if full else v * [0, 0, 1, 1]
        c = v if full else v * [1, 1, 0, 0]
        return 1j * (np.einsum("i,ijk->jk", d, REMOVE)
                     + np.einsum("i,ijk->jk", c @ J, RAISE))

    mats = []
    for terms in polys:
        op = np.zeros_like(F)
        for z, word in terms:
            if theta is not None and conjugate:
                z = np.conj(z)
            val = z * F
            for v in (word[::-1] if reverse and theta is not None else word):
                val = val @ field(v)
            op += val
        mats.append(op)
    check(np.linalg.norm(mats[-1]) < TOL, "adjacent repeated row")
    return np.array(mats)[:, 3, :]


def main():
    worst, minimum, entries, tests = 0., 0., 0, 0
    controls = dict.fromkeys(("order", "phase", "coefficient", "mass", "Klein", "transport"), 0.)

    def error(a, b):
        return np.max(np.abs(a-b))

    def miss(k, a, b):
        controls[k] = max(controls[k], error(a, b))

    rng = np.random.default_rng(3052092)
    blocks = []
    for _ in range(3):
        z = rng.normal(size=(4, 4)) + 1j*rng.normal(size=(4, 4))
        a = (z + z.conj().T) / 7
        blocks.append(a - np.trace(a) * I / 4)
    polys = [samples(101+j) for j in range(3)]
    for mu, gamma in enumerate(GAMMAS):
        r = -gamma @ CHI
        plus, minus = (I+gamma)/2, (I-gamma)/2
        cut = -CHI @ plus + CHI @ minus
        cross = scatter(plus) + scatter(minus)
        for t, m in ((0., 0.), (.17, 0.), (.36, .41), (.22, -.37)):
            mass = expm(m*MASS)
            for full in (False, True):
                right = [rows(full, p) for p in polys]
                left = [rows(full, p, -C @ gamma) for p in polys]
                rolled = [rows(full, p, C @ gamma) for p in polys]
                kernel = []
                for i, j in product(range(3), repeat=2):
                    h = np.block([[blocks[j], cut.conj().T], [cut, -r @ blocks[i] @ r.conj().T]])
                    # In low,high order the right action is on the low tensor factor.
                    # The parity string on the high fields hits the even filled bra.
                    state = mass @ exterior(h, t) @ mass.T
                    gram = left[i] @ state.T @ right[j].T
                    # After the signed half-period move the right action is high.
                    # The parity string now crosses the low reflected insertion.
                    shifted = mass @ exterior(ROLL @ h @ ROLL.T, t) @ mass.T
                    phys = (rolled[i] @ PARITY) @ shifted @ right[j].T
                    gen = np.kron(lift(blocks[j]), F) + np.kron(F, lift(blocks[i]).conj()) + cross
                    evolved = expm_multiply(csr_matrix(t * gen), np.kron(START, START)).reshape(16, 16)
                    doubled = (right[i] @ mass).conj() @ evolved.T @ (right[j] @ mass).T
                    worst = max(worst, error(gram, phys), error(gram, doubled))
                    check(worst < TOL, (mu, t, m, full, i, j, worst))
                    kernel.append(gram)
                    entries += gram.size
                    miss("order", gram, rows(full, polys[i], -C @ gamma, False) @ state.T @ right[j].T)
                    miss("coefficient", gram,
                         rows(full, polys[i], -C @ gamma, True, False) @ state.T @ right[j].T)
                    miss("phase", gram, rolled[i] @ state.T @ right[j].T)
                    miss("mass", gram, (right[i] @ mass).conj() @ evolved.T @ right[j].T)
                    miss("Klein", phys, rolled[i] @ shifted @ right[j].T)
                    miss("transport", phys, rolled[i] @ PARITY @ state @ right[j].T)
                whole = np.block([kernel[0:3], kernel[3:6], kernel[6:9]])
                check(error(whole, whole.conj().T) < TOL, "adjoint")
                minimum = min(minimum, np.linalg.eigvalsh(whole)[0])
                check(minimum > -TOL, (mu, t, m, full, minimum))
                tests += 1
    check(entries == 10368 and tests == 32 and min(controls.values()) > 1e-6, controls)
    print(f"PASS {entries} entries, {tests} Gram tests, max error {worst:.3g}, minimum {minimum:.3g}")
    print("Negative controls " + ", ".join(f"{k} {v:.3g}" for k, v in controls.items()))


if __name__ == "__main__":
    main()
