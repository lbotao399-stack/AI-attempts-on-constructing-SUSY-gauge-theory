"""Finite recursions for local_transfer.md and local_bv.md.

The matrices and measured scalar series are inputs. This module does not
replace or simulate the unmarked RG integrations. Use exact SymPy matrices
for the former and the sparse graded.Poly class for the latter.
"""
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from runpy import run_path

import sympy as sp

_graded = run_path(str(Path(__file__).with_name("graded.py")))
Poly, variables, unit = (_graded[k] for k in ("Poly", "variables", "unit"))


@dataclass(frozen=True)
class Step:
    """Data for one coarse level with consecutive child groups of equal size.

    projection gives P_3 in common frames, one forcing column/matrix per
    parent, transfer(child_index, array) applies the actual linear map.
    Distinct child maps are allowed. Multiple RHS columns batch source pairs.
    """
    side: int
    projection: sp.MatrixBase
    forcing: tuple
    transfer: object

    def children(self, parent):
        count = self.side**4
        return range(parent*count, (parent+1)*count)

    def aggregate(self, arrays, parent):
        indices = iter(self.children(parent))
        first = next(indices)
        terms = (self.transfer(i, arrays[i]) for i in indices)
        return sum(terms, self.transfer(first, arrays[first]))


@dataclass
class Calibration:
    """Raw correction, corrected trajectory, P_3 readings, Q-sequence and inverses."""
    vertices: list
    trajectory: list
    readings: list
    remainders: list
    inverse_sums: list


def calibrate(steps, raw_column):
    """Equations (6)-(8). Steps are in order from the stop toward the fine end.

    raw_column represents D_N, including the slot conversions. Its columns
    must be in calibrated coordinates. All child maps return matrices in
    their parent's common frame. Scores and measurements never enter here.
    """
    if not steps or not raw_column.cols:
        raise ValueError("a nonempty tree and reading space are required")
    rank = raw_column.cols
    rhs = steps[0].forcing[0].cols if steps[0].forcing else 0
    size = len(steps)
    columns, inverse = [None]*(size+1), [None]*size
    remainder, removed = [None]*(size+1), [None]*size
    for i, step in enumerate(steps):
        if type(step.side) is not int or step.side < 1 or not step.forcing or not rhs:
            raise ValueError("each step needs a side and nonempty forcing data")
        if step.projection.rows != rank or any(
                f.shape != (step.projection.cols, rhs) for f in step.forcing):
            raise ValueError("inconsistent reading space or forcing data")
        if i and len(step.forcing) != len(steps[i-1].forcing)*steps[i-1].side**4:
            raise ValueError("inconsistent number of parents")
    tips = len(steps[-1].forcing)*steps[-1].side**4
    columns[-1] = [raw_column]*tips
    remainder[-1] = [sp.zeros(raw_column.rows, rhs)]*tips

    for s in reversed(range(size)):
        step = steps[s]
        columns[s], inverse[s], removed[s], remainder[s] = [], [], [], []
        for j, force in enumerate(step.forcing):
            image = step.aggregate(columns[s+1], j)
            # This is the inverse of L^4 M_s, not the inverse of M_s.
            back = (step.projection*image).inv()
            calibrated = image*back
            a = force if s+1 == size else step.aggregate(remainder[s+1], j)+force
            z = step.projection*a
            columns[s].append(calibrated)
            inverse[s].append(back)
            removed[s].append(z)
            remainder[s].append(a-calibrated*z)

    read = [[sp.zeros(rank, rhs)]*len(steps[0].forcing)]
    for s, step in enumerate(steps):
        next_layer = []
        for j, old in enumerate(read[s]):
            new = inverse[s][j]*(old-removed[s][j])
            next_layer.extend([new]*step.side**4)
        read.append(next_layer)
    path = [[q+d*v for q, d, v in zip(qs, ds, vs, strict=True)]
            for qs, ds, vs in zip(remainder, columns, read, strict=True)]
    return Calibration(path[-1], path, read, remainder, inverse)


# Markers in the same class are still distinct exterior generators.
TYPES = {("E", "U7"), ("O", "U7"), ("E", "U9"), ("O", "U9"),
         ("E", "E", "E", "U9")}


def scalar_subtraction(empty, labels, include_triple=True):
    """Project log of the normalized scalar after setting all spectators to zero.

    labels is the list of odd marker types indexed from zero. Order is carried
    by the polynomial, so no extra sign is introduced by type selection.
    """
    if not empty:
        raise ValueError("normalized scalar polynomial required")
    n = len(next(iter(empty))[1])
    one = unit(n)
    if any(mask >> len(labels) or mask.bit_count() % 2 or any(p) or len(p) != n
           for mask, p in empty) or empty.get((0, (0,)*n)) != 1:
        raise ValueError("expected an even marker series with body one")
    if set(labels) - {"U9", "U7", "E", "O"}:
        raise ValueError("unknown marker")
    # The augmentation has degree at least two. Retain through degree four.
    inc = Poly((key, v) for key, v in (empty-one).items() if key[0].bit_count() <= 4)
    log4 = inc-Fraction(1, 2)*(inc*inc)
    out = Poly()
    for (mask, p), v in log4.items():
        typ = tuple(sorted(x for i, x in enumerate(labels) if mask & (1 << i)))
        if typ in TYPES and (len(typ) == 2 or include_triple):
            out[(mask, p)] = v
    return out


class SourceShear:
    """Pull back (2)-(3) of local_bv.md with x, y followed by extra variables.

    Odd coordinates: x_0,...,x_{n-1},Y*_0,...,Y*_{m-1},...
    Even coordinates: y_0,...,y_{m-1},X*_0,...,X*_{n-1},...
    corrections is the sequence (-K,G_1,...,G_{m-1}). Each entry is an
    exterior polynomial in x alone, with the given even coordinate count.
    """
    def __init__(self, n, n_even, corrections):
        self.n, self.m, self.n_even = n, len(corrections), n_even
        if min(n, self.m) < 1 or n_even < n+self.m:
            raise ValueError("inconsistent coordinates")
        for g in corrections:
            if any(mask >> n or mask == 0 or mask.bit_count() % 2 or
                   len(p) != n_even or any(p) for mask, p in g):
                raise ValueError("expected positive even degree in x only")
        self.base = list(corrections)
        ys = variables(n+self.m, n_even)[0][n:]
        self.lift = [sum((y*g.odd(i) for y, g in zip(ys, self.base)), Poly())
                     for i in range(n)]

    def pull(self, f, inverse=False, lift=True):
        """Taylor expansion in even coordinates terminates by nilpotence."""
        out = f
        for j, delta in enumerate(self.base+(self.lift if lift else [])):
            if not delta:
                continue
            term = out
            order = 1
            while term:
                term = Fraction(-1 if inverse else 1, order)*(delta*term.even(j))
                out = out+term
                order += 1
        return out

    def laplacian(self, f):
        a = sum((f.even(self.m+i).odd(i) for i in range(self.n)), Poly())
        b = sum((f.odd(self.n+j).even(j) for j in range(self.m)), Poly())
        return b-a
