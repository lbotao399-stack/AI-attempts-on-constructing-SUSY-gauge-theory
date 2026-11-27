"""Hermitian indefinite LAPACK solve with inertia from the block pivots."""

import ctypes as ct
import ctypes.util
from pathlib import Path
import sys
import numpy as np


def factor_solve(matrix, rhs):
    path = next((str(f) for f in (Path(sys.prefix) / "lib/liblapack.so",) if f.exists()), None)
    if path is None:
        from scipy.linalg.lapack import get_lapack_funcs

        trf, trs = get_lapack_funcs(("hetrf", "hetrs"), (matrix,))
        fact, piv, info = trf(matrix, lower=1, overwrite_a=1, lwork=64 * len(matrix))
        if info:
            raise ArithmeticError(("zhetrf", info))
        solution, info = trs(fact, piv, rhs, lower=1, overwrite_b=1)
    else:
        lib = ct.CDLL(path)
        if not hasattr(lib, "zhetrf_") or not hasattr(lib, "zhetrs_"):
            raise RuntimeError("LP64 LAPACK missing")
        if (
            matrix.dtype != np.complex128
            or rhs.dtype != np.complex128
            or not matrix.flags.f_contiguous
            or not rhs.flags.f_contiguous
        ):
            raise ValueError("complex Fortran storage required")
        fact = matrix
        solution = rhs
        c = ct.c_int
        n = c(len(matrix))
        nrhs = c(rhs.shape[1])
        lw = c(64 * n.value)
        info_c = c()
        piv = np.zeros(n.value, dtype=np.int32)
        work = np.empty(lw.value, dtype=complex)

        def arg(a):
            return ct.c_void_p(a.ctypes.data)

        ref = ct.byref
        uplo = ct.c_char(b"L")
        lib.zhetrf_(ref(uplo), ref(n), arg(fact), ref(n), arg(piv), arg(work), ref(lw), ref(info_c))
        if info_c.value:
            raise ArithmeticError(("zhetrf", info_c.value))
        lib.zhetrs_(
            ref(uplo),
            ref(n),
            ref(nrhs),
            arg(fact),
            ref(n),
            arg(piv),
            arg(solution),
            ref(n),
            ref(info_c),
        )
        info = info_c.value
    if info:
        raise ArithmeticError(("zhetrs", info))
    neg = 0
    logdet = 0.0
    i = 0
    smallest = float("inf")
    while i < len(piv):
        if piv[i] > 0:
            signs = [fact[i, i].real]
            i += 1
        else:
            if i + 1 >= len(piv) or piv[i] != piv[i + 1]:
                raise ArithmeticError("Invalid Hermitian two-pivot")
            a, b = fact[i, i].real, fact[i + 1, i + 1].real
            off = fact[i + 1, i]
            larger = (a + b) / 2 + np.copysign(np.hypot((a - b) / 2, abs(off)), a + b)
            signs = [larger, (a * b - abs(off) ** 2) / larger]
            i += 2
        for v in signs:
            if not np.isfinite(v) or v == 0:
                raise ArithmeticError("Zero or nonfinite pivot")
            neg += int(v < 0)
            logdet += np.log(abs(v))
            smallest = min(smallest, abs(v))
    return solution, neg, float(logdet), float(smallest)
