"""Enclose a physical Wilson inertia using two shifted Hermitian factorizations."""
import ctypes as ct
from fractions import Fraction
import hashlib
import math
from pathlib import Path
import subprocess
import sys
import time

import numpy as np
from certify_stencil import matrix


def upper_frobenius(array):
    """Round components away from zero and accumulate their integer squares."""
    denominator = 1 << 20
    total = 0
    for start in range(0, len(array), 32):
        panel = array[start:start + 32]
        for component in (panel.real, panel.imag):
            scaled = np.abs(component) * denominator
            if not np.all(np.isfinite(scaled)) or scaled.max() >= 1 << 30:
                raise ArithmeticError('Factor outside the checked range')
            integers = np.ceil(scaled).astype(np.int64).reshape(-1)
            step = min(len(integers), (1 << 62) // max(1, int(integers.max())**2))
            for i in range(0, len(integers), step):
                piece = integers[i:i + step]
                total += int(piece @ piece)
    root = math.isqrt(total)
    return Fraction(root + (root * root != total), denominator)


def factor(array):
    path = Path(sys.prefix) / 'lib/liblapack.so'
    if not path.exists():
        from scipy.linalg.lapack import get_lapack_funcs
        trf = get_lapack_funcs('hetrf', (array,))
        result, piv, info = trf(array, lower=True, lwork=64 * len(array), overwrite_a=True)
    else:
        lib = ct.CDLL(str(path))
        n = ct.c_int(len(array))
        size = ct.c_int(64 * len(array))
        info_out = ct.c_int()
        piv = np.zeros(len(array), dtype=np.int32)
        work = np.empty(size.value, dtype=np.complex128)
        low = ct.c_char(b'L')
        ref = ct.byref
        ptr = lambda a: ct.c_void_p(a.ctypes.data)
        lib.zhetrf_(ref(low), ref(n), ptr(array), ref(n), ptr(piv),
                    ptr(work), ref(size), ref(info_out))
        result, info = array, info_out.value
    if info:
        raise ArithmeticError(('hetrf', info))
    return result, piv


def quantize(array):
    # Only the rounded factors define the comparison matrix. The residual
    # includes this rounding. Scaling by a power of two is exact here.
    for start in range(0, len(array), 32):
        panel = array[start:start + 32]
        for component in (panel.real, panel.imag):
            if not np.isfinite(component).all() or np.max(np.abs(component)) >= 1024:
                raise ArithmeticError('Nonfinite or oversized proposed factor')
            component[:] = np.rint(component * (1 << 40)) / (1 << 40)


def shifted_bound(h, shift, lib):
    n = len(h)
    l = h.copy(order='F')
    indices = np.arange(n)
    l[indices, indices] += float(shift)
    l, piv = factor(l)
    quantize(l)
    diag = l.diagonal().real.copy()
    pairs = {}
    order = np.arange(n, dtype=np.int32)
    neg = 0
    j = 0
    while j < n:
        if piv[j] > 0:
            if diag[j] == 0:
                raise ArithmeticError('Singular one-pivot')
            neg += int(diag[j] < 0)
            mark, other, end = j, int(piv[j]) - 1, j + 1
        else:
            if j + 1 >= n or piv[j + 1] != piv[j]:
                raise ArithmeticError('Invalid pivot pair')
            off = l[j + 1, j]
            pairs[j] = off
            l[j + 1, j] = 0
            x, y = Fraction(float(diag[j])), Fraction(float(diag[j + 1]))
            det = x * y - Fraction(float(off.real))**2 - Fraction(float(off.imag))**2
            if det == 0:
                raise ArithmeticError('Singular two-pivot')
            neg += 1 if det < 0 else 2 * int(x + y < 0)
            mark, other, end = j + 1, -int(piv[j]) - 1, j + 2
        if not mark <= other < n:
            raise ArithmeticError('Invalid pivot interchange')
        if mark != other:
            l[[mark, other], :j] = l[[other, mark], :j]
            order[[mark, other]] = order[[other, mark]]
        j = end
    for j in range(n):
        l[:j, j] = 0
        l[j, j] = 1
    digest = hashlib.sha256()
    for j in range(n):
        digest.update(l[j:, j].astype('<c16', copy=False).tobytes())
    digest.update(diag.astype('<f8', copy=False).tobytes())
    digest.update(order.astype('<i4', copy=False).tobytes())
    for j, off in pairs.items():
        digest.update(j.to_bytes(4, 'little'))
        digest.update(np.asarray(off, dtype='<c16').tobytes())
    m = np.empty_like(l, order='F')
    for j in range(n):
        m[:, j] = l[:, j] * diag[j]
    for j, off in pairs.items():
        m[:, j] += l[:, j + 1] * off
        m[:, j + 1] += l[:, j] * off.conjugate()
    ld_norm = upper_frobenius(m)
    l_norm = upper_frobenius(l)
    d_norm = upper_frobenius(diag)
    if pairs:
        d_norm += 2 * upper_frobenius(np.array(list(pairs.values())))
    func = lib.lower_residual
    func.restype = ct.c_double
    func.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_double]
    observed = func(n, m.ctypes.data, l.ctypes.data, h.ctypes.data, order.ctypes.data, float(shift))
    if not math.isfinite(observed):
        raise ArithmeticError('Invalid product bound')
    def gamma(count):
        return Fraction(count, 2**53 - count)
    error = (4 * n * Fraction(observed) + 4 * gamma(16*n + 64) * ld_norm * l_norm
             + 4 * gamma(32) * l_norm * l_norm * d_norm)
    return dict(negative=neg, two_pivots=len(pairs), factor_sha256=digest.hexdigest(),
                max_component_residual=observed, norm_L_upper=str(l_norm),
                norm_LD_upper=str(ld_norm), norm_D_upper=str(d_norm),
                error_upper_units_2m40=math.ceil(error * (1 << 40)))


def orient(p, side, mass, bits, shift, lib, *, notify=None, sample_error=Fraction(0)):
    begin = time.monotonic()
    h = matrix(p, side, mass, bits)
    physical_error = Fraction(84, 1 << bits)
    reports = []
    for s in (-shift, shift):
        report = shifted_bound(h, s, lib)
        reports.append(report)
        if notify:
            notify(dict(kind='factor', shift=str(s), **report))
    gaps = [shift - Fraction(r['error_upper_units_2m40'], 1 << 40) - physical_error for r in reports]
    count = reports[0]['negative']
    certified = (min(gaps) > 0 and count == reports[1]['negative'] and (count - len(h)//2) % 2 == 0)
    return dict(N=side, mass=str(mass), integer_quaternion_sha256=hashlib.sha256(p.astype('<i4').tobytes()).hexdigest(),
                dimension=len(h), color_bits=bits, physical_matrix_error=str(physical_error), shift=str(shift),
                lower=reports[0], upper=reports[1], margin=str(min(gaps)), certified=certified,
                sample_error=str(sample_error), normalized_sample_certified=bool(certified and min(gaps)>sample_error),
                negative=count if certified else None, sign=(1 if (count-len(h)//2)%4==0 else -1) if certified else None,
                elapsed_s=round(time.monotonic()-begin, 3))


def build_lib(out):
    src = Path(__file__).with_name('product_bound.c')
    args = ['cc', '-std=c11', '-O3', '-fno-fast-math', '-ffp-contract=off', '-fPIC', '-shared']
    if sys.platform.startswith('linux'):
        args.append('-fopenmp')
    subprocess.run(args + [str(src), '-o', str(out)], check=True)
    return ct.CDLL(str(out.resolve()))
