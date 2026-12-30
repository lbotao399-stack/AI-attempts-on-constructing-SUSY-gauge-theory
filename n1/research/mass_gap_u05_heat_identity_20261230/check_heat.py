"""Eight-mode cross-check of exterior coefficients. The matrix and Pfaffian paths are separate."""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

from functools import cache
from itertools import combinations
from math import log, sqrt
import numpy as np
from scipy.linalg import expm


def require(condition, reason):
    if not condition:
        raise SystemExit("FAIL " + str(reason))


N = 8
ONE = np.eye(N)
J = np.kron(np.eye(N // 2), [[0., 1.], [-1., 0.]])
G = np.diag([1., 1., -1., -1.] * (N // 4))
C = -J @ G
OCCUPIED = sum(1 << j for j in range(N) if G[j, j] > 0)
WORDS = [w for k in range(N + 1) for w in combinations(range(N), k)]
BRA = np.eye(1 << N)[OCCUPIED]


def create(i):
    matrix = np.zeros((1 << N, 1 << N), complex)
    for j in range(1 << N):
        if not (j >> i & 1):
            matrix[j + (1 << i), j] = (-1) ** (j % (1 << i)).bit_count()
    return matrix


def fock():
    a = np.array([create(i) for i in range(N)])
    b = a.transpose(0, 2, 1)
    j_a = np.einsum("ij,jkl->ikl", J, a)
    full = 1j * (b + j_a)
    x = np.where((G.diagonal() > 0)[:, None, None], 1j * j_a, 1j * b)
    seed = sum(a[i] @ a[i + 1] for i in range(0, N, 2))
    mass = sum(a[i] @ a[i + 1] if G[i, i] > 0 else -b[i] @ b[i + 1]
               for i in range(0, N, 2))
    return a, b, x, full - x, expm(seed)[:, 0], mass


def read_rows(fields):
    bra = {(): BRA}
    for w in WORDS[1:]:
        bra[w] = bra[w[:-1]] @ fields[w[-1]]
    return np.stack([bra[w] for w in WORDS])


def reference(kernel, contact):
    @cache
    def pf(w):
        if not w:
            return 1.
        return sum((-1) ** (j - 1) * kernel[w[0], w[j]] * pf(w[1:j] + w[j+1:])
                   for j in range(1, len(w)))

    @cache
    def exterior(w):
        parity = sum(j - i for i, j in enumerate(w))
        return (-1) ** parity * pf(tuple(i for i in range(N) if i not in w))

    @cache
    def ordered(left, rest):
        if not rest:
            return exterior(left)
        return ordered(left + rest[:1], rest[1:]) - sum(
            (-1) ** (j - 1) * contact[rest[0], rest[j]] *
            ordered(left, rest[1:j] + rest[j+1:])
            for j in range(1, len(rest)) if contact[rest[0], rest[j]])

    return np.array([exterior(w) for w in WORDS]), np.array([ordered((), w) for w in WORDS])


def gap(a, b):
    return float(np.max(np.abs(a - b)))


def run():
    rng = np.random.default_rng(235641)
    raw = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
    h = (raw + raw.conj().T) / 6
    h = (h - J @ h.conj() @ J) / 2
    h = h - np.trace(h) * ONE / N
    matrices = [h, h + .13 * ONE, -G, G, 0 * G, np.diag([-1., -1.] + [1.] * 6)]
    times = [0., .2, log(2.) / 2, 1.1]
    masses = [-1., -.5, -.22, 0., .37, .75]
    a, b, x, y, start, mass_op = fock()
    active = read_rows(x)
    mixed = {m: read_rows(sqrt(1 - m) * x + y / sqrt(1 - m)) for m in masses}
    mass_ops = {m: expm(m * mass_op) for m in masses}
    errors, controls = [], np.zeros(6)
    singular = 0
    for H in matrices:
        require(gap(H, H.conj().T) < 1e-12 and gap(H.T @ J, J @ H) < 1e-12,
                "self-duality")
        lift = sum(H[i, j] * (a[i] @ b[j]) for i in range(N) for j in range(N))
        for u in times:
            evolution = expm(u * lift)
            moving = evolution @ start
            e = expm(2 * u * H)
            filling = np.linalg.solve(ONE + e, e)
            d0 = (ONE + G @ (2 * filling - ONE)) / 2
            z = np.sqrt(np.linalg.det(ONE + e))
            z2 = np.exp(np.logaddexp(0, 2 * u * np.linalg.eigvalsh(H)).sum() / 2)
            require(z.real > 0 and abs(z / z2 - 1) < 1e-11, "heat scalar")
            for m in masses:
                ket = mass_ops[m] @ moving
                kernel = C @ (m * ONE + (1 - m) * d0)
                require(gap(kernel, -kernel.T) < 2e-13, "skew mass kernel")
                plain, normal = reference(kernel, C)
                scale = np.array([sqrt(1 - m) ** len(w) for w in WORDS])
                actual = mixed[m] @ ket / z
                centered = (active @ ket / z) * scale
                errors += [gap(actual, plain), gap(centered, normal)]
                if abs(plain[0]) < 1e-13:
                    singular += 1
                    require(abs(actual[-1] - 1) < 1e-11, "top coefficient at zero vacuum")
                wrong_order = mixed[m] @ (evolution @ (mass_ops[m] @ start)) / z
                controls = np.maximum(controls, [
                    gap(actual * z, plain), gap(centered / scale, normal), gap(plain, normal),
                    gap(normal, reference(kernel, -C)[1]), gap(wrong_order, plain),
                    gap(actual, reference(C @ (m * ONE + (1 - m) * d0.T), C)[0])])
    require(max(errors) < 2e-10 and min(controls) > 1e-4 and singular > 0,
            (max(errors), controls, singular))
    print(f"PASS {len(errors)//2} cases, {len(WORDS)} words each, raw and ordered, "
          f"{singular} singular vacua, max error {max(errors):.3g}, "
          f"{len(controls)} controls (min {min(controls):.3g})")


if __name__ == "__main__":
    run()
