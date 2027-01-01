"""Rational finite-radius counts for mass-cut-reading.md. No lattice inputs included."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lift_ranks import interval, multiplicity


def _array(a):
    rows = [list(map(Q, row)) for row in a]
    if rows and any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("ragged block")
    return rows


def _shape(a):
    return len(a), len(a[0]) if a else 0


def _assemble(p, f, q, weight):
    p, f, q = map(_array, (p, f, q))
    if len(q) != len(f):
        raise ValueError("F and Q must use the same row tests")
    if p and f and len(p[0]) != len(f[0]):
        raise ValueError("P and F must use the same columns")
    u = len(q[0]) if q else 0
    return ([[weight*x for x in row]+[Q(0)]*u for row in p] +
            [row+[weight*x for x in incoming] for row, incoming in zip(f, q)])


def count(p, f, q, *, threshold, exponent, errors=(0, 0, 0), imag=None):
    """Counts above threshold sqrt(r) on measured real or complex blocks.

    p, f, q are B1 P, F_r, B2 Q, with no scaling applied. Each is a
    row list. Use [] for absent rows and [[], ...] for absent columns.
    imag, if used, is a triple of matching imaginary parts.
    errors bounds the operator-norm measurement error of each unweighted
    block in the same order. No error bound for the physical limit is assumed.
    """
    tau = Q(threshold)
    if not 0 < tau < 1 or type(exponent) is not int or exponent <= 0:
        raise ValueError("require 0 < threshold < 1 and positive integer exponent")
    ep, ef, eq = map(Q, errors)
    if min(ep, ef, eq) < 0:
        raise ValueError("negative measurement error")
    weight = tau**(-2*exponent)
    blocks = tuple(map(_array, (p, f, q)))
    real = _assemble(*blocks, weight)
    imaginary = None
    if imag is not None:
        parts = tuple(map(_array, imag))
        if tuple(map(_shape, parts)) != tuple(map(_shape, blocks)):
            raise ValueError("inconsistent imaginary blocks")
        imaginary = _assemble(*parts, weight)
    if not real or not real[0]:
        return (0, 0)
    return interval(real, tau, weight*max(ep, eq)+ef, imag=imaginary)


def length_bound(read, birth, length):
    """Interval for the finite-radius difference, including charge-only cuts."""
    if type(birth) is not int or type(length) is not int or length <= 0:
        raise ValueError("integer grade and positive integer length required")
    c = birth + 2*length - 2
    return multiplicity(read(birth, c), read(birth, c+2),
                        read(birth-2, c), read(birth-2, c+2))
