"""One-direction scalar projection for already calibrated rational readings.

These functions implement the finite linear operations of four-products.md.
These routines use real coordinates. Complex bilinear tensors need their
real and imaginary parts combined with the appropriate signs.
The basis of the subspace being discarded must already be selected.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import add, matrix, product, solve
from lift_ranks import transpose


def coefficients(ordinary, v):
    """Minimum norm coefficients for the centered cluster columns."""
    c, v = matrix(ordinary), matrix(v)
    t = transpose(c)
    return product(t, solve(product(c, t), v))


def remove(span, v):
    """Project off a full column rank span in row coordinates."""
    if not span:
        return matrix(v)
    a, v = matrix(span), matrix(v)
    t = transpose(a)
    return add(v, product(a, solve(product(t, a), product(t, v))), -1)


def output(vector, lower, symmetry, incoming, line):
    """Project to the top grade, symmetry, cohomology, then a specified line.

    symmetry acts after taking the grade (it can be oblique). incoming
    consists of independent columns in the resulting top symmetry block.
    """
    v = product(matrix(symmetry), remove(lower, vector))
    v = remove(incoming, v)
    x = matrix(line)
    if len(x[0]) != 1 or len(v[0]) != 1:
        raise ValueError("expected single output and line")
    t = transpose(x)
    return solve(product(t, x), product(t, v))[0][0]


def pair(readings, x, y):
    """Each slice is the connected two-cluster matrix at one output row."""
    x, y = matrix(x), matrix(y)
    if len(x[0]) != 1 or len(y[0]) != 1:
        raise ValueError("expected a single input per factor")
    # Bilinear: a transpose, without conjugating the first coefficient.
    return [[product(transpose(x), product(matrix(t), y))[0][0]]
            for t in readings]


def connected(raw, first, second, left_mean, right_mean, both, vacuum):
    """Evaluate Cov((A-<A>)(B-<B>),W) in the displayed field order.

    first and second are <A W>, <B W>. both is <A B>, vacuum is <W>.
    """
    return (raw-left_mean*second-right_mean*first-both*vacuum
            +2*left_mean*right_mean*vacuum)
