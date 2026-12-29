"""Local normalized matrix vertex and one real directional derivative.

Input Y is the rectangular positive-chirality row matrix including y.
The output scalar is log J, not J, in the positive exponent convention.
"""
from pathlib import Path
from runpy import run_path

import numpy as np

cutoff = run_path(str(Path(__file__).with_name("higgs_filter.py")))["cutoff"]


def radial(values, threshold):
    """Return the even factor r_b(lambda^2) and d/d lambda on a real vector."""
    if threshold < 1 or not np.isfinite(threshold):
        raise ValueError("finite threshold >=1 required")
    x = np.asarray(values, dtype=float)
    w = np.abs(x)
    r, dr = np.ones_like(x), np.zeros_like(x)
    large = w >= 2*threshold
    r[large] = 1/w[large]
    dr[large] = -r[large]/x[large]
    mid = (w > threshold) & ~large
    t = ((x[mid]/threshold)**2-1)/3
    f = 1-cutoff(1+t)
    df = f*(1-f)*(t**-2+(1-t)**-2)*2*x[mid]/(3*threshold**2)
    r[mid] = 1-f+f/w[mid]
    dr[mid] = df*(1/w[mid]-1)-f/w[mid]/x[mid]
    return r, dr


def normalized(Y, threshold=1.):
    y = np.asarray(Y, dtype=complex)
    if y.ndim != 2:
        raise ValueError("a rectangular coupling matrix is required")
    u, s, vh = np.linalg.svd(y, full_matrices=False)
    r, _ = radial(s, threshold)
    if np.all(r == 1):
        return y.copy(), 0.
    return (u*(s*r))@vh, -4*float(np.log(r).sum())


def dilation(y):
    a, b = y.shape
    return np.block([[np.zeros((a, a)), y], [y.conj().T, np.zeros((b, b))]])


def direction(Y, Z, threshold=1.):
    """Real derivative along Y+epsilon Z, via a Hermitian dilation."""
    y, z = np.asarray(Y, dtype=complex), np.asarray(Z, dtype=complex)
    if y.ndim != 2 or y.shape != z.shape:
        raise ValueError("matrix and direction need the same rectangular size")
    val, u = np.linalg.eigh(dilation(y))
    coord = u.conj().T@dilation(z)@u
    r, dr = radial(val, threshold)
    f = val*r
    df = r+val*dr
    den = val[:, None]-val[None, :]
    tol = 5.e-8*(1+np.maximum(np.abs(val[:, None]), np.abs(val)))
    # The symmetric derivative average approximates the divided difference
    # to second order at nearly equal eigenvalues.
    quot = np.divide(f[:, None]-f[None, :], den, where=np.abs(den)>tol,
                     out=(df[:, None]+df[None, :])/2)
    g = u@(coord*quot)@u.conj().T
    dl = -2*float((dr/r)@coord.diagonal().real)
    return g[:len(y), len(y):], dl


def local(phi, generators, y, threshold=1.):
    """Vectorized lifting of a complex scalar background, returning site logs."""
    x = np.asarray(phi, dtype=complex)
    if x.ndim != 2 or len(x) < 1:
        raise ValueError("use site rows of the scalar field")
    mass = y*np.einsum("xi,aij->xaj", x.conj(), 1j*generators)
    m, s = zip(*(normalized(row, threshold) for row in mass))
    return np.array(m), np.array(s)
