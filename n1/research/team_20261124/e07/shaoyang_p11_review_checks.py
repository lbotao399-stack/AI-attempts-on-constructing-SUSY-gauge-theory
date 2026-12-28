"""Independent P11 reviewer checks; direct 2x2 links and full 972x972 Wilson H.

Distinct reviewer: OpenAI ChatGPT /root/independent_review.
No author module is imported; this verifies finite statements only.
"""
import itertools
import json
import hashlib
import os
from pathlib import Path
import platform
import sys
import numpy as np
import sympy as sp

I2 = sp.eye(2)
P = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
     sp.diag(1, -1)]
q = sp.Rational(3, 5) * I2 - sp.I * sp.Rational(4, 5) * P[2]
j = -sp.I * P[0]
n = 3


def link(x, mu, holonomy=True):
    if mu == 0 and x[0] == n - 1 and holonomy:
        return j
    if mu == 1:
        return q ** (x[2] % 3)
    return I2


def shift(x, mu, sign):
    y = list(x)
    y[mu] = (y[mu] + sign) % n
    return tuple(y)


def path_product(x, path, holonomy):
    ans = I2
    for mu, sign in path:
        if sign > 0:
            ans = ans * link(x, mu, holonomy)
            x = shift(x, mu, 1)
        else:
            x = shift(x, mu, -1)
            ans = ans * link(x, mu, holonomy).H
    return sp.simplify(ans)


def field(x, mu, nu, holonomy):
    paths = [((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
             ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
             ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
             ((nu, -1), (mu, 1), (nu, 1), (mu, -1))]
    F = sp.zeros(2)
    for path in paths:
        loop = path_product(x, path, holonomy)
        F += (loop - loop.H) / 8
    return tuple(sp.simplify(sp.I * sp.trace(s * F)) for s in P)


I4 = np.eye(4, dtype=complex)
gamma = [np.diag([1, 1, -1, -1]).astype(complex)]
for sigma in P:
    s = np.array(sigma).astype(complex)
    gamma.append(np.block([[np.zeros((2, 2)), 1j * s],
                           [-1j * s, np.zeros((2, 2))]]))
g5 = gamma[0] @ gamma[1] @ gamma[2] @ gamma[3]
C2 = np.array([[0, 1], [-1, 0]], dtype=complex)
C4 = np.block([[np.zeros((2, 2)), C2], [C2, np.zeros((2, 2))]])
for mu in range(4):
    assert np.array_equal(gamma[mu].T @ C4, -C4 @ gamma[mu])
    for nu in range(4):
        assert np.array_equal(gamma[mu] @ gamma[nu] + gamma[nu] @ gamma[mu],
                              2 * int(mu == nu) * I4)

sites = list(itertools.product(range(n), repeat=4))
lookup = {x: i for i, x in enumerate(sites)}
dim, volume = 12 * len(sites), len(sites)
big_g5 = np.kron(np.eye(3 * volume), g5)
big_C = np.kron(np.eye(3 * volume), C4)
receipts = []
for holonomy in (True, False):
    fields = {}
    for t, r in itertools.product(range(n), range(3)):
        x = (t, 0, r, 0)
        fields[t, r] = {plane: field(x, *plane, holonomy)
                        for plane in itertools.combinations(range(4), 2)}
        assert all(v[:2] == (0, 0) for v in fields[t, r].values())
        assert all(v == (0, 0, 0) for plane, v in fields[t, r].items()
                   if plane not in ((0, 1), (1, 2)))
    magnetic = [fields[0, r][1, 2][2] for r in range(3)]
    assert magnetic == [sp.Rational(4, 25), -sp.Rational(8, 5), sp.Rational(4, 25)]
    electric = [sum(fields[t, r][0, 1][2] for r in range(3))/3 for t in range(n)]
    assert electric == ([sp.Rational(88, 625), 0, -sp.Rational(88, 625)]
                        if holonomy else [0, 0, 0])

    adjoints = {}
    for t, r, mu in itertools.product(range(n), range(3), range(4)):
        U = link((t, 0, r, 0), mu, holonomy)
        R = sp.Matrix(3, 3, lambda a, b: sp.simplify(sp.trace(P[a] * U * P[b] * U.H)/2))
        assert R.T * R == sp.eye(3)
        adjoints[t, r, mu] = np.array(R).astype(complex)

    D = 4 * np.eye(dim, dtype=complex)
    B = np.zeros((dim, 4), dtype=complex)
    A = np.zeros((4, dim), dtype=complex)
    for x in sites:
        i = lookup[x]
        sl = slice(12 * i, 12 * (i + 1))
        for mu in range(4):
            y = shift(x, mu, 1)
            k = lookup[y]
            sy = slice(12 * k, 12 * (k + 1))
            sign = -1 if mu == 0 and x[0] == n - 1 else 1
            R = sign * adjoints[x[0], x[2] % 3, mu]
            D[sl, sy] -= np.kron(R, (I4 - gamma[mu]) / 2)
            D[sy, sl] -= np.kron(R.conj().T, (I4 + gamma[mu]) / 2)
        for color in range(3):
            Fgamma = sum((complex(v[color]) * gamma[mu] @ gamma[nu]
                          for (mu, nu), v in fields[x[0], x[2] % 3].items()),
                         np.zeros((4, 4), dtype=complex))
            f = np.sin(np.pi * x[0]/n)
            ix = slice(12 * i + 4 * color, 12 * i + 4 * color + 4)
            B[ix, :] = f * Fgamma
            A[:, ix] = f * Fgamma

    skew_error = np.linalg.norm(big_C @ D + (big_C @ D).T, ord=np.inf)
    hermitian_error = np.linalg.norm(big_g5 @ D - (big_g5 @ D).conj().T, ord=np.inf)
    assert skew_error < 1e-13 and hermitian_error < 1e-13
    H0 = big_g5 @ D
    eval0 = np.linalg.eigvalsh(H0)
    nullity = int(np.sum(np.abs(eval0) < 1e-11))
    assert nullity == (4 if holonomy else 0)
    m = 1/(2592*n*n)
    H = H0 + m * big_g5
    evals, U = np.linalg.eigh(H)
    b = n ** (-1/8)
    # At N=3 only the four Cartan zero-momentum eigenvectors overlap
    # the source inside the low band; no inverse of H0 is used.
    def eta(s):
        t = np.abs(s)/b
        out = np.zeros_like(t)
        out[t <= .5] = 1
        mid = (t > .5) & (t < 1)
        # A C-infinity flat transition, inside the original HE cutoff class.
        # The stable logistic form avoids overflow at either plateau edge.
        odds = 1/(1-t[mid])-1/(t[mid]-.5)
        vals = np.empty_like(odds)
        plus = odds >= 0
        z = np.exp(-odds[plus])
        vals[plus] = z/(1+z)
        vals[~plus] = 1/(1+np.exp(odds[~plus]))
        out[mid] = vals
        return out
    coeff = eta(evals)/evals
    mass_pair = m * (A @ U) @ (coeff[:, None] * (U.conj().T @ big_g5 @ B)) / volume
    exact_scalar = -(float(electric[-1]) * np.sin(np.pi/n)/n)**2 \
                   -(32/(75*n*np.tan(np.pi/(2*n))))**2
    if holonomy:
        difference = np.linalg.norm(mass_pair-exact_scalar*I4, ord=2)
        assert difference < 2e-10
        assert np.linalg.norm(mass_pair, ord=2) > 1/20
    else:
        difference = np.linalg.norm(mass_pair, ord=2)
        assert difference < 1e-10
    receipts.append({'holonomy': holonomy, 'dimension': dim, 'kernel_dimension_m0': nullity,
                     'C_D_skew_error': skew_error, 'H_hermitian_error': hermitian_error,
                     'mass_low_operator_norm_times_g_over_V': float(np.linalg.norm(mass_pair, ord=2)),
                     'difference_from_expected': float(difference)})

print(json.dumps({'independent_method': 'direct 2x2 matrix clovers; complete 972x972 H, all colors/spins/sites',
                  'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  'runtime': {'python': platform.python_version(), 'numpy': np.__version__,
                              'sympy': sp.__version__, 'platform': platform.platform()},
                  'invocation': {'python_executable': sys.executable,
                                 'script': str(Path(__file__).resolve()),
                                 'isolated': bool(sys.flags.isolated),
                                 'dont_write_bytecode': bool(sys.dont_write_bytecode),
                                 'OPENBLAS_NUM_THREADS': os.environ.get('OPENBLAS_NUM_THREADS'),
                                 'OMP_NUM_THREADS': os.environ.get('OMP_NUM_THREADS')},
                  'portable_command': 'OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B n1/research/team_20261124/e07/shaoyang_p11_review_checks.py',
                  'N': n, 'checks': receipts, 'result': 'PASS',
                  'scope': 'finite CPU cross-check; no gauge expectation or scale proof'}, indent=2))
