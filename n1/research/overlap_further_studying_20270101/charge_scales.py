"""Smooth counts for real rational charge data as in charge-scales.md."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import add, eye, matrix, product, solve
from lift_ranks import transpose


def trace_count(d, scale, twice_alpha):
    """Compute tr(1 - (1 + M^(2 alpha) d^t d)^-1) exactly."""
    if scale <= 1 or not isinstance(twice_alpha, int) or twice_alpha <= 0:
        raise ValueError("Need M > 1 and positive integer 2 alpha")
    d = matrix(d)
    n = len(d[0])
    gram = product(transpose(d), d)
    inv = solve(add(eye(n), gram, Q(scale)**twice_alpha), eye(n))
    return Q(n)-sum(row[i] for i, row in enumerate(inv))


def lift_window(d, scale, order, offset=3):
    """Return the observable for a source cut, without rounding or fitting."""
    if not isinstance(order, int) or order < 1:
        raise ValueError("Need a positive integral lifting order")
    if not isinstance(offset, int) or not 1 <= offset <= 3:
        raise ValueError("Choose integer offset 1, 2 or 3")
    return (trace_count(d, scale, 12*order + 2*offset)
            - trace_count(d, scale, 12*order - 2*offset))


def error_bound(columns, scale, order, norm_error, offset=3):
    """Measurement error contribution only. Does not bound finite-scale bias."""
    if (not isinstance(columns, int) or columns < 1 or scale <= 1 or
            not isinstance(order, int) or order < 1 or norm_error < 0 or
            not isinstance(offset, int) or not 1 <= offset <= 3):
        raise ValueError("Invalid dimensions or error parameters")
    m = Q(scale)
    return columns*Q(norm_error)*(m**(6*order+offset) + m**(6*order-offset))
