"""Extended skew kinetic matrix and local word reduction of heat_lift.md.

Numerical reference routines. The block order of kinetic() is eta, xi.
The symbolic routine reduce_word() uses the odd slot order xi, eta, chi
followed by arbitrary spectators. Its polynomials use graded.py.
"""
from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.linalg import expm

graded = run_path(str(Path(__file__).with_name("graded.py")))


def kinetic(K, J, chirality):
    """K is the Hermitian heat generator uH including all AP signs."""
    n = len(J)
    I = np.eye(n)
    if (K.shape != (n, n) or J.shape != (n, n) or chirality.shape != (n, n)
            or not np.allclose(K.T@J, J@K, atol=1e-12, rtol=1e-12)
            or not np.allclose(K.conj().T, K, atol=1e-12, rtol=1e-12)
            or abs(np.trace(K)) > 1e-11
            or not np.allclose(J.T, -J) or not np.allclose(J@J, -I)
            or not np.allclose(chirality.T@J, J@chirality)):
        raise ValueError("inconsistent heat generator or spin conventions")
    return np.block([[-J@(I+chirality)/2, 1j*J],
                     [1j*J, J@(I+expm(2*K))]])


def reduce_word(word, J, chirality, mass):
    """Apply (4) including hits on Y = (eta+chi)^T mass (eta+chi)/2.

    word is a graded.Poly with no even variables. The physical bits in
    the answer retain their original positions so several local reductions
    can be composed after fixing the block order.
    """
    n = len(J)
    P = (np.eye(n)+chirality)/2
    I = 1j*np.linalg.inv(J)
    Poly = graded["Poly"]
    z = graded["variables"](3*n, 0)[0]
    y = I@mass
    term = [sum((complex(-1j*P[i, k]+y[i, k])*z[n+k]
                 +complex(y[i, k])*z[2*n+k] for k in range(n)), Poly())
            for i in range(n)]
    out = Poly()
    for (m, p), c in word.items():
        if p:
            raise ValueError("only odd variables in this implementation")
        a = Poly({(m & ~((1 << n)-1), ()): c})
        for i in reversed(range(n)):
            if (m >> i) & 1:
                a = sum((complex(t)*a.odd(n+j) for j, t in enumerate(I[i]) if t),
                        term[i]*a)
        out = out+a
    return out
