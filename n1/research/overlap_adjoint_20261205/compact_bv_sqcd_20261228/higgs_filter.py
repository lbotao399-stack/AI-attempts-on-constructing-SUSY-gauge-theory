"""Numerical Yukawa and insertion matrices for higgs_reduction.md.

The returned spin order is L_lambda, chi_lambda, L_psi, chi_psi.
The principal fields are L-B chi. The optional scaling divides chosen
L_lambda coordinates by R inside the integral, so their Jacobian R^k
must be accounted for by the caller.
"""
from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.linalg import block_diag

op = run_path(str(Path(__file__).with_name("overlap.py")))


def cutoff(s):
    """Smooth, exactly constant to the left of 1 and to the right of 2."""
    s = np.asarray(s, dtype=float)
    y = np.ones_like(s)
    y[s >= 2] = 0.
    active = (s > 1) & (s < 2)
    x = s[active]-1
    y[active] = np.exp(-np.logaddexp(0., 1/(1-x)-1/x))
    return y


def mass_filter(M, length):
    if not np.allclose(M, M.T, atol=1e-10) or length < 0:
        raise ValueError("symmetric mass and scalar norm required")
    # SVD avoids forming a squared matrix near a rank drop.
    _, h, right = np.linalg.svd(M)
    values = cutoff(h*h/np.hypot(1., length))
    return (right.conj().T*values)@right


def filtered(dg, dw, phi, generators, y, *, original=False, broken=(), R=1.):
    """Return scaled signed spin form and the two maps to principal fields."""
    vol, n = phi.shape
    d = len(generators)
    a, b = 4*vol*d, 4*vol*n
    if (R <= 0 or generators.shape != (d, n, n) or np.max(np.abs(
            generators+generators.swapaxes(1, 2)), initial=0.) > 1e-13):
        raise ValueError("positive R and real skew generators required")
    mass = y*np.einsum("xi,aij->xaj", phi.conj(), 1j*generators)
    size = 2*(a+b)
    form = np.zeros((size, size), dtype=complex)
    B = [[], []]
    plus = (np.eye(4)+op["CHI"])/2
    xi = np.ones(d)
    xi[list(broken)] = 1./R
    for x, Y in enumerate(mass):
        M = np.block([[np.zeros((d, d)), Y], [Y.T, np.zeros((n, n))]])
        F = np.eye(n+d) if original else mass_filter(M, np.linalg.norm(phi[x]))
        for block, s in enumerate((F[:d, :d], F[d:, d:])):
            B[block].append(np.kron(plus, s)+np.kron(np.eye(4)-plus, s.conj()))
        p = slice(4*d*x, 4*d*(x+1))
        q = slice(2*a+4*n*x, 2*a+4*n*(x+1))
        Y0 = Y*xi[:, None]
        form[p, q] = np.kron(op["CP"], Y0)+np.kron(op["CM"], Y0.conj())
        form[q, p] = -form[p, q].T
    fields = []
    for j, (start, h, r, D) in enumerate(((0, a, d, dg), (2*a, b, n, dw))):
        C = op["spin_lift"](op["C"], vol, r)
        A = C@D
        F = block_diag(*B[j])
        S = np.tile(xi, 4*vol) if j == 0 else np.ones(h)
        i, k = slice(start, start+h), slice(start+h, start+2*h)
        form[i, i] += S[:, None]*A*S
        form[i, k] -= S[:, None]*(A@F)
        form[k, i] = -form[i, k].T
        form[k, k] += F.T@A@F-C
        fields.append((start, S, F))
    return form, fields
