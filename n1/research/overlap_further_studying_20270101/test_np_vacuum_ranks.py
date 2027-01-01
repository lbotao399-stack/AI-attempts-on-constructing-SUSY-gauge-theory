"""Synthetic Ward measurements. Exact rational checks, no lattice values."""

from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from vacuum_ranks import assemble, band, quotient_rank
from axial_inversion import eye, zero


def data(active, M, widths):
    # Exact x=(2,-1), W x=b. The large zeroth and response
    # columns cancel before the small rank becomes visible.
    W = [[1, 0], [0, 1], [-1, 2]]
    b = [2, -1, -4]
    D = [row[:widths] for row in eye(4)]
    for i, e in enumerate((0, 6, 6, 12)):
        if i < widths:
            D[i][i] *= active[i]*Q(1, M**e)
    B1 = [[Q(1+i+j, 7) for j in range(widths)] for i in range(4)]
    B2 = [[Q(i-j, 5) for j in range(widths)] for i in range(4)]
    B0 = [[d-2*v+w for d, v, w in zip(r, s, t, strict=True)]
          for r, s, t in zip(D, B1, B2, strict=True)]
    return W, b, [B0, B1, B2]


def check():
    M = 100
    for active in ((1, 1, 1, 1), (1, 0, 1, 0), (0, 0, 0, 0)):
        for width in (2, 3, 4):
            args = data(active, M, width)
            for cut in range(5):
                C = [r[:cut] for r in eye(4)] if cut else None
                assert quotient_rank(*args, C) == sum(active[cut:width])
            for s in (1, 2):
                n = sum(a for a, j in zip(active[:width], (0, 1, 1, 2)) if s == j)
                lo, hi = Q(1, M**(6*s+1)), Q(1, M**(6*s-1))
                assert band(*args, lower=lo, upper=hi, errors=(lo/4, lo/5)) == (n, n)
    # A truly complex example. W=1+i, b=-1+i, x=i. B1=1+2i.
    # B0=2-i leaves precisely the tiny positive imaginary part.
    tau = Q(1, M**6)
    real = ([[1]], [-1], [[[2]], [[1]]])
    imag = ([[1]], [1], [[[-1+tau]], [[2]]])
    assert quotient_rank(*real, imag=imag) == 1
    assert quotient_rank(*real, [[0]], imag=(*imag, [[1]])) == 0
    assert band(*real, lower=tau/3, upper=3*tau, imag=imag) == (1, 1)
    assert band(*real, lower=tau/3, upper=3*tau, imag=imag,
                errors=(1, 0))[0] == 0
    # Boundary convention is strict at the bottom and inclusive at the top.
    plain = ([[1]], [0], [[[tau]], [[0]]])
    assert band(*plain, lower=tau, upper=2*tau) == (0, 0)
    assert band(*plain, lower=tau/2, upper=tau) == (1, 1)
    for f in (lambda: quotient_rank([[0]], [0], plain[2]),
              lambda: quotient_rank(*plain, [[0]]),
              lambda: quotient_rank([[1], [2]], [1, 3], plain[2]),
              lambda: assemble([[1]], [], plain[2]),
              lambda: band(*plain, lower=1, upper=2, errors=(-1, 0)),
              lambda: band(*plain, lower=1, upper=2, imag=(zero(1, 2), [0], plain[2]))):
        try:
            f()
        except ValueError:
            pass
        else:
            raise AssertionError("invalid data passed")
    print("45 exact rank tests, 18 bands, complex cancellations and endpoints passed")


if __name__ == "__main__":
    check()
