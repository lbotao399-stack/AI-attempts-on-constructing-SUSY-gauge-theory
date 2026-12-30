"""Cross-check Wilson and pairing conventions in a two-site, one-color channel test.

The first evaluation uses only exterior minors of an eight-dimensional matrix.
The other uses a signed superoperator on the half Fock algebra.
This is an algebra test, not a two-site torus or a numerical Yang-Mills estimate.
"""

from itertools import product
import os

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from scipy.linalg import expm
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import expm_multiply

TOL = 5e-10
EYE = np.eye(4)
GRADING = np.diag([1, 1, -1, -1])
PAULI = [np.array(m, complex) for m in (
    [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]
)]
GAMMAS = [np.kron(PAULI[1], s) for s in PAULI] + [np.kron(PAULI[0], np.eye(2))]
LOWER = np.eye(16)
START = np.array([int(j in (0, 3, 12, 15)) for j in range(16)], complex)


def check(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def pair_terms():
    """A ket includes both or neither member of each ordered Weyl pair."""
    for present in product((0, 1), repeat=4):
        slots = [i for i in range(8) if present[i // 2]]
        changes = sum(int(b != (j % 2 == 0)) for j, b in enumerate(present))
        yield slots, changes


PAIRS = tuple(pair_terms())


def minors(matrix, time, mass):
    """Matrix element of the exterior action. The empty minor is one."""
    transfer = expm(time * matrix)
    result = 0j
    for rows, power in PAIRS:
        for cols, _ in PAIRS:
            if len(rows) == len(cols):
                result += mass**power * np.linalg.det(transfer[np.ix_(rows, cols)])
    return result


def creation(p):
    """Occupation bits are in increasing spin order on one side."""
    out = np.zeros((16, 16), complex)
    for j in range(16):
        if not j & (1 << p):
            out[j | (1 << p), j] = (-1) ** ((j & ((1 << p) - 1)).bit_count())
    return out


RAISE = [creation(j) for j in range(4)]


def drift(h):
    return sum(h[i, j] * RAISE[i] @ RAISE[j].conj().T
               for i, j in product(range(4), repeat=2))


def scatter(projector):
    out = np.zeros((256, 256), complex)
    for v in projector.T:
        a = sum(c * r for c, r in zip(v, RAISE))
        out += np.kron(a, a.conj()) + np.kron(a.conj().T, a.T)
    return out


def doubled_reading(data, time, mass):
    g = expm_multiply(csr_matrix(time * data), np.kron(START, START))
    bra = (LOWER[3] + mass * (LOWER[0] + LOWER[15]) + mass**2 * LOWER[12])
    return np.kron(bra, bra) @ g


def examples():
    rng = np.random.default_rng(3051686)
    for _ in range(3):
        a = rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4))
        a = (a + a.conj().T) / 7
        yield a - np.trace(a) * EYE / 4


def run():
    blocks = tuple(examples())
    ops = [drift(a) for a in blocks]
    check(max(abs(np.trace(a)) for a in blocks) < TOL, "nonzero trace")
    worst = 0.0
    least = 0.0
    crossed = 0.0
    mass_wrong = 0.0
    imag = 0.0
    entries = 0
    grams = 0
    for axis, gamma in enumerate(GAMMAS):
        rotate = -gamma @ GRADING
        plus, minus = (EYE + gamma) / 2, (EYE - gamma) / 2
        mid, end = scatter(plus), scatter(minus)
        check(np.allclose(rotate @ rotate, -EYE), "rotation")
        check(np.allclose(gamma @ GRADING, -GRADING @ gamma), "chirality")
        for time, mass in ((0.0, -1.0), (0.0, 0.7), (0.13, 0.0),
                           (0.36, 0.41), (0.22, -0.37)):
            kernels = []
            for sign in (1, -1):
                out = np.empty((3, 3), complex)
                # A backward row at the middle, a forward row with thermal minus
                # at the other exit. Vary the latter sign only.
                cut = -GRADING @ plus + sign * GRADING @ minus
                for i, j in product(range(3), repeat=2):
                    high = -rotate @ blocks[j] @ rotate.conj().T
                    matrix = np.block([[blocks[i], cut.conj().T], [cut, high]])
                    reference = minors(matrix, time, mass)
                    generator = (np.kron(ops[i], LOWER) + np.kron(LOWER, ops[j].conj())
                                 + mid + sign * end)
                    alt = doubled_reading(generator, time, mass)
                    if time == 0:
                        check(abs(reference - (1 + mass)**4) < TOL, "zero time")
                    if i == j == 0 and time > 0 and mass != 0:
                        mass_wrong = max(mass_wrong, abs(reference - minors(matrix, time, -mass)))
                    worst = max(worst, abs(alt - reference))
                    check(abs(alt - reference) < TOL, (axis, time, mass, sign, i, j, alt, reference))
                    out[i, j] = reference
                    entries += 1
                imag = max(imag, np.max(np.abs(out.imag)))
                check(np.max(np.abs(out - out.conj().T)) < TOL, "Hermitian exchange")
                kernels.append(out.real)
            a, p = kernels
            crossed = max(crossed, np.max(np.abs(a - p)))
            joint = np.block([[a, p], [p, a]])
            eigenvalue = np.linalg.eigvalsh(joint)[0]
            least = min(eigenvalue, least)
            check(eigenvalue > -TOL, (axis, time, mass, eigenvalue))
            grams += 1
    check(entries == 360 and grams == 20, "coverage")
    check(min(mass_wrong, crossed, imag) > 1e-6, "inactive sign or conjugation control")
    print(f"PASS {entries} complex readings, {grams} joint Gram tests, tolerance {TOL:g}")
    print(f"max discrepancy {worst:.3g}, truncated minimum eigenvalue {least:.3g}")
    print(f"largest mass response {mass_wrong:.3g}, seam response {crossed:.3g}, imaginary part {imag:.3g}")


if __name__ == "__main__":
    run()
