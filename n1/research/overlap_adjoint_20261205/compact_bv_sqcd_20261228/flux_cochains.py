"""Central two-cochains on a periodic four-cube, in additive Z/n units.

A k-cochain is an integer array of shape (binom(4,k), side,side,side,side).
The leading index uses increasing axis tuples in lexicographic order.
Apply each calculation componentwise for a product of cyclic groups.
The tree goes along the axes in a specified order from each block center.
"""
from itertools import combinations, product

import numpy as np


AXES = tuple(range(4))
PAIRS = tuple(combinations(AXES, 2))


def _check(A, k, modulus):
    if modulus < 2 or not np.issubdtype(A.dtype, np.signedinteger):
        raise ValueError("use signed integers and modulus at least two")
    if A.ndim != 5 or A.shape[0] != len(tuple(combinations(AXES, k))) or len(set(A.shape[1:])) != 1:
        raise ValueError("expected a cochain on a four-cube")
    return A.shape[1]


def _size(A, k, L, modulus):
    side = _check(A, k, modulus)
    if L < 1 or L % 2 != 1 or side % L:
        raise ValueError("use an odd block side dividing the lattice side")
    return side


def differential(A, k, modulus):
    """Cubical coboundary, in particular curvature at k=1."""
    n = _check(A, k, modulus)
    if k not in (0, 1, 2, 3):
        raise ValueError("degree must be from 0 through 3")
    sources = tuple(combinations(AXES, k))
    targets = tuple(combinations(AXES, k+1))
    out = np.zeros((len(targets),)+(n,)*4, dtype=np.int64)
    for i, axes in enumerate(targets):
        for j, axis in enumerate(axes):
            f = A[sources.index(axes[:j]+axes[j+1:])].astype(np.int64)
            out[i] += (-1)**j * (np.roll(f, -1, axis=axis)-f)
    return out % modulus


def wall(side, flux, modulus):
    """A closed representative with six plane products flux."""
    if len(flux) != 6 or side < 1:
        raise ValueError("positive side and six flux entries required")
    out = np.zeros((6,)+(side,)*4, dtype=np.int64)
    for k, (a, b) in enumerate(PAIRS):
        out[(k,)+tuple(-1 if j in (a, b) else slice(None) for j in AXES)] = flux[k]
    return out % modulus


def periods(B, modulus):
    _check(B, 2, modulus)
    values = []
    for f, pair in zip(B, PAIRS, strict=True):
        family = f.sum(axis=pair, dtype=np.int64) % modulus
        value = int(family.flat[0])
        if np.any(family != value):
            raise ValueError("plane periods depend on transverse coordinates")
        values.append(value)
    return tuple(values)


def coarse(A, k, L, modulus):
    """T*: add the fine k-cells in each subdivided coarse cell."""
    n = _size(A, k, L, modulus)
    cols = tuple(combinations(AXES, k))
    out = np.zeros((len(cols),)+(n//L,)*4, dtype=np.int64)
    for i, directions in enumerate(cols):
        for offset in product(*(range(L) if j in directions else (0,) for j in AXES)):
            out[i] += A[(i,)+tuple(slice(x, None, L) for x in offset)]
    return out % modulus


def replicate(A, k, L, modulus):
    """P*: put the coarse cochain on cell crossings of nearest-root blocks."""
    n = _check(A, k, modulus)
    if L < 1 or L % 2 != 1:
        raise ValueError("positive odd block side required")
    x = np.arange(n*L)
    roots = (x+L//2)//L % n
    cross = x % L == L//2
    idx = np.ix_(*[roots]*4)
    out = np.empty((len(A),)+(n*L,)*4, dtype=np.int64)
    for i, directions in enumerate(combinations(AXES, k)):
        out[i] = A[i][idx]
        for j in directions:
            out[i] *= cross.reshape(tuple(-1 if axis == j else 1 for axis in AXES))
    return out % modulus


def _tree(d, order):
    return [(j, 1 if d[j] >= 0 else -1) for j in order for _ in range(abs(d[j]))]


def _boundary(offset, direction, L, order):
    target = list(offset)
    target[direction] += 1
    crossed = target[direction] > L//2
    if crossed:
        target[direction] -= L
    return (_tree(offset, order)+[(direction, 1)]
            + [(j, -s) for j, s in reversed(_tree(target, order))]
            + [(direction, -1)]*(L if crossed else 0))


def _fill(loop):
    """Adjacent swaps reduce a lifted edge loop to four backtracks."""
    loop = list(loop)
    if any(sum(sign for j, sign in loop if j == a) != 0 for a in AXES):
        raise ValueError("the lifted word must be closed")
    for stop in reversed(range(1, len(loop))):
        pos = [0]*4
        for i in range(stop):
            a, u = loop[i]
            b, v = loop[i+1]
            if a > b:
                lower = pos.copy()
                lower[a] += min(u, 0)
                lower[b] += min(v, 0)
                yield PAIRS.index((b, a)), tuple(lower), -u*v
                loop[i], loop[i+1] = loop[i+1], loop[i]
            j, sign = loop[i]
            pos[j] += sign


def tree_correction(B, L, modulus, order=AXES):
    """c(e) in flux_blocks.md (3), using arbitrary ordered coordinate trees."""
    n = _size(B, 2, L, modulus)
    if sorted(order) != list(AXES) or np.any(differential(B, 2, modulus)):
        raise ValueError("expected an axis order and a closed two-cochain")
    out = np.zeros((4,)+(n,)*4, dtype=np.int64)
    offsets = range(-(L//2), L//2+1)
    roots = np.arange(0, n, L)

    def at(displacement):
        return np.ix_(*[(roots+delta) % n for delta in displacement])

    for d in product(offsets, repeat=4):
        destination = at(d)
        for axis in AXES:
            value = np.zeros((n//L,)*4, dtype=np.int64)
            for p, shift, sign in _fill(_boundary(d, axis, L, order)):
                value += sign*B[p][at(shift)]
            out[axis][destination] = value % modulus
    return out
