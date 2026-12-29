"""Nearest-neighbor finite-layer action in layers.md.

The input H includes no heat coefficient. Use one H per real block and
a list of nonnegative steps. Majorana convention is a positive exponent.
The ordering of fields in the extended matrix is eta, chi, bar_1, a_1,
..., bar_m, a_m. The bar letters are independent Grassmann variables.
"""
from dataclasses import dataclass

import numpy as np
from scipy.linalg import block_diag


@dataclass
class Ratio:
    D: np.ndarray
    sign: np.ndarray
    log_heavy: float
    log_plus: np.ndarray
    log_minus: np.ndarray


def _steps(steps):
    steps = np.asarray(steps, dtype=float)
    if steps.ndim != 1 or np.any(steps < 0) or not np.all(np.isfinite(steps)):
        raise ValueError("a list of finite, nonnegative steps is required")
    return steps


def ratio(H, chirality, steps):
    """Stable rational kernel including exact zeros of individual factors."""
    steps = _steps(steps)
    if (H.shape != chirality.shape or H.shape != (len(H), len(H))
            or not np.allclose(H, H.T.conj(), atol=1e-10, rtol=1e-10)):
        raise ValueError("Hermitian H and a matching chirality are required")
    spec, vectors = np.linalg.eigh(H)
    a = np.outer(steps, spec)
    with np.errstate(divide="ignore"):
        p, q = [2*np.log(np.abs(1+t)).sum(axis=0) for t in (a, -a)]
    logc = np.logaddexp(p, q)
    value = np.tanh((p-q)/2)
    S = (vectors*value)@vectors.T.conj()
    return Ratio((np.eye(len(H))+chirality@S)/2, S, logc.sum()/2, p, q)


def onsite_log_pf(masses, lists):
    """Log of the oriented, spin-integrated on-site mass polynomial."""
    steps = [_steps(x) for x in lists]
    m = np.asarray(masses, dtype=complex)
    if m.shape != (len(lists),)*2 or not np.allclose(m, m.T):
        raise ValueError("one real color list per row of a symmetric mass")
    d = np.array([np.prod(((1-3*x)/(1+3*x))**2) for x in steps])
    constant = sum(4*np.log1p(3*x).sum() for x in steps)
    return constant+2*np.linalg.slogdet(np.eye(len(d))+d[:, None]*m)[1]


def covariance(J, chirality, m):
    """Ordered two-point matrix at zero generator on an arbitrary spin space."""
    n, G = len(J), chirality
    if not isinstance(m, (int, np.integer)) or m < 0:
        raise ValueError("layer count must be a nonnegative integer")
    I = np.eye(n)
    P, Q, C = (I+G)/2, (I-G)/2, -J@G
    T = np.block([[P@J, P], [Q, -Q@J]])
    D = np.block([[-1j*G, -1j*C], [0*G, 0*G]])
    L = np.kron(np.ones((m, m)), (T-T.T)/2)
    d = np.arange(m)
    L += np.kron(np.sign(d[None, :]-d[:, None]), (T+T.T)/2)
    B = np.tile(D, (1, m))
    return np.block([[block_diag(2*C, -C), B], [-B.T, L]])


def kinetic(H, J, chirality, steps):
    """Return the extended skew matrix and its reference at H=0."""
    steps = _steps(steps)
    ref = -np.linalg.inv(covariance(J, chirality, len(steps)))
    n = len(J)
    skew = ref.copy()
    for k, r in enumerate(steps):
        start = 2*(k+1)*n
        i, j = slice(start, start+n), slice(start+n, start+2*n)
        skew[i, j] += 2*r*H
        skew[j, i] -= 2*r*H.T
    return skew, ref


def reflection(chirality, C, gamma4, m):
    """Reversing antilinear reflection on one site's external generators."""
    R, S = gamma4@chirality, C@gamma4
    B = np.block([[0*R, -R], [R, 0*R]])
    return block_diag(S, S, *([B]*m))


def local_kinetic(H, J, chirality, steps):
    """Assemble (1) directly, with no auxiliary or spectral inversions."""
    steps = _steps(steps)
    n, m, C = len(H), len(steps), -J@chirality
    if m < 1:
        raise ValueError("there must be at least one layer")
    I = np.eye(n)
    N = 2*(1+m)*n
    M = np.zeros((N, N), dtype=complex)

    def write(a, b, X):
        i, j = slice(n*a, n*(a+1)), slice(n*b, n*(b+1))
        M[i, j] += X
        if a != b:
            M[j, i] -= X.T

    write(0, 0, C/2)
    write(1, 1, -C)
    write(0, 2, -1j*I)
    write(0, 3, -1j*J)
    write(2, 2, 2*J)
    write(3, 3, -2*J)
    for j, t in enumerate(steps):
        first = 2+2*j
        slots = [first]
        if j+1 < m:
            write(first, first+3, 2*I)
            write(first+2, first+1, -2*I)
            slots.append(first+2)
        for a in slots:
            for b in slots:
                write(a, b+1, 2*t*H)
    return M


def dyadic_steps(delta, upper, repeats=1):
    """Return full dyadic-interval steps and the a priori operator bound."""
    if not (0 < delta <= upper and isinstance(repeats, int) and repeats >= 1):
        raise ValueError("need a gapped positive interval and positive repeat count")
    k = max(1, int(np.ceil(np.log2(upper/delta))))
    r = np.exp2(-np.arange(k))/(np.sqrt(2)*delta)
    rate = (np.sqrt(2)-1)/(np.sqrt(2)+1)
    return np.tile(r, repeats), rate**(2*repeats)
