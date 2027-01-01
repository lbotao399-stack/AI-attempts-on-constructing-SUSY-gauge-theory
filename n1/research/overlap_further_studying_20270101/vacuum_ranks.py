"""Real or complex rational vacuum blocks. No physical measurements included."""

from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import matrix
from lift_ranks import interval, positive, product, transpose


def assemble(W, b, blocks, C=None):
    """Eq. (3). blocks in order B_0 through B_p, b flat, C optional."""
    W = matrix(W)
    p = len(W[0])
    b = list(map(Q, b))
    if len(b) != len(W) or len(blocks) != p+1:
        raise ValueError("wrong low vector or number of response blocks")
    B = [matrix(a) for a in blocks]
    rows, width = len(B[0]), len(B[0][0])
    if any(len(a) != rows or len(a[0]) != width for a in B):
        raise ValueError("response blocks need the same dimensions")
    C = matrix(C) if C is not None else [[] for _ in range(rows)]
    if len(C) != rows:
        raise ValueError("ordinary columns need the same exterior list")
    H = []
    for w, z in zip(W, b, strict=True):
        for i in range(width):
            H.append([v if i == j else Q(0) for v in w+[-z] for j in range(width)]
                     + [Q(0)]*len(C[0]))
    for i in range(rows):
        H.append([v for a in B[1:]+B[:1] for v in a[i]]+C[i])
    return H


def _parts(real, imag):
    if imag is not None:
        if (len(real) != len(imag) or len(real[0]) != len(imag[0])
                or len(real[0][0]) != len(imag[0][0])
                or len(real[2][0]) != len(imag[2][0])
                or len(real[2][0][0]) != len(imag[2][0][0])):
            raise ValueError("incompatible complex data")
    return assemble(*real), None if imag is None else assemble(*imag)


def quotient_rank(W, b, blocks, C=None, *, imag=None):
    """Eq. (4) on exact data, assuming consistent Ward rows and injective P.

    For complex data pass imag=(W_im,b_im,blocks_im,C_im), omitting C_im
    if C is absent. The low column rank and ordinary rank are checked.
    """
    if imag is not None and len(imag) == 3:
        imag = (*imag, None)
    if imag is not None and ((C is None) != (imag[3] is None)):
        raise ValueError("missing imaginary columns")
    H, I = _parts((W, b, blocks, C), imag)
    p = len(W[0])
    if _rank(W, imag[0] if imag else None) < p:
        raise ValueError("rank-deficient low block")
    joined = [list(row)+[rhs] for row, rhs in zip(W, b, strict=True)]
    ij = ([list(row)+[rhs] for row, rhs in zip(imag[0], imag[1], strict=True)]
          if imag else None)
    if _rank(joined, ij) != p:
        raise ValueError("inconsistent exact Ward calibration")
    c = len(C[0]) if C is not None else 0
    if c and _rank(C, imag[3] if imag else None) < c:
        raise ValueError("rank-deficient ordinary columns")
    return _rank(H, I)-p*len(blocks[0][0])-c


def _rank(A, I):
    from lift_ranks import doubled
    a = matrix(A) if I is None else doubled(A, I)
    if len(a) > len(a[0]):
        a = transpose(a)
    return positive(product(a, transpose(a))) // (1 if I is None else 2)


def band(W, b, blocks, *, lower, upper, imag=None, errors=(0, 0)):
    """Enclose the count in (lower,upper] of Eq. (6) on one finite level.

    For complex data pass imag=(W_im,b_im,blocks_im). Use certified
    operator errors for the joined low and bottom blocks, respectively.
    """
    lo, hi = Q(lower), Q(upper)
    e, f = map(Q, errors)
    if e < 0 or f < 0 or not 0 < lo < hi:
        raise ValueError("require nonnegative errors and 0 < lower < upper")
    if imag is not None and len(imag) != 3:
        raise ValueError("do not include quotient columns in a band test")
    H, I = _parts((W, b, blocks), imag)
    l, h = interval(H, lo, e+f, imag=I), interval(H, hi, e+f, imag=I)
    return max(0, l[0]-h[1]), l[1]-h[0]
