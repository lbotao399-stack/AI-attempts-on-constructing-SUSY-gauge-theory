"""Exact inverse coherent symbols, coincident CAR terms and native clock shifts."""

from functools import lru_cache
from itertools import product

import sympy as sp


def inverse_symbols():
    modes, dim = 3, 8
    c = []
    for i in range(modes):
        entries = {(k ^ (1 << i), k): (-1)**((k % (1 << i)).bit_count())
                   for k in range(dim) if k & (1 << i)}
        c.append(sp.SparseMatrix(dim, dim, entries))
    # Occupation factor Gamma(M) on the full exterior space.
    m = sp.Matrix([[2, 1, 0], [1, 3, 1], [0, 1, 2]])
    p = sp.Matrix([[0, 1+sp.I, 2], [-1-sp.I, 0, sp.I], [-2, -sp.I, 0]])
    assert m.is_positive_definite and p.T == -p and m*p != p*m
    occupied = [[i for i in range(modes) if k & (1 << i)] for k in range(dim)]
    gamma = sp.Matrix(dim, dim, lambda i, j:
                      m.extract(occupied[i], occupied[j]).det()
                      if len(occupied[i]) == len(occupied[j]) else 0)
    zero, eye = sp.zeros(dim), sp.eye(dim)
    shear = -sum((p[i, j]*c[i]*c[j] for i in range(modes)
                  for j in range(i+1, modes)), zero)
    assert shear**2 == zero
    f = ((eye+shear)*gamma*(eye+shear.H)).applyfunc(sp.expand)
    rows = c + [a.T for a in c]
    left = [(f.inv()*a*f).applyfunc(sp.expand) for a in c]
    coherent = left + rows[modes:]
    symbols = m.inv().row_join(p.H).col_join(sp.zeros(modes).row_join(sp.eye(modes)))
    for i, row in enumerate(rows):
        assert (sum((symbols[i, j]*coherent[j] for j in range(2*modes)), zero)
                - row).applyfunc(sp.expand) == zero

    @lru_cache(None)
    def ordered(word):
        # Wedge product with all annihilation variables before creation variables.
        polynomial = {0: sp.Integer(1)}
        for i in word:
            nxt = {}
            for mask, value in polynomial.items():
                for j, coefficient in enumerate(symbols.row(i)):
                    bit = 1 << j
                    if coefficient and not mask & bit:
                        key = mask | bit
                        sign = (-1)**((mask >> (j+1)).bit_count())
                        nxt[key] = nxt.get(key, 0) + sign*value*coefficient
            polynomial = nxt
        return polynomial

    @lru_cache(None)
    def symbol(word):
        if not word:
            return {0: sp.Integer(1)}
        # Expand all disjoint pairings of the original elementary rows.
        result = {}

        def pair(active, singles, coefficient):
            if not active:
                for mask, value in ordered(tuple(singles)).items():
                    result[mask] = result.get(mask, 0) + coefficient*value
                return
            i, rest = active[0], active[1:]
            pair(rest, singles+[i], coefficient)
            for offset, j in enumerate(rest):
                if j >= modes:
                    continue
                contact = p.H[i, j] if i < modes else int(i-modes == j)
                if contact:
                    pair(rest[:offset]+rest[offset+1:], singles,
                         coefficient*(-1)**offset*contact)
        pair(word, [], 1)
        return result

    @lru_cache(None)
    def monomial(mask):
        result = eye
        for j, row in enumerate(coherent):
            if mask & (1 << j):
                result = result*row
        return result

    words = [w for length in range(4) for w in product(range(6), repeat=length)]
    words += [(0, 4, 2, 3, 1, 5), (3, 0, 4, 1, 5, 2), (0, 3, 0, 3, 0, 3)]
    for word in words:
        expected = eye
        for i in word:
            expected = expected*rows[i]
        evaluated = sum((v*monomial(mask) for mask, v in symbol(word).items()), zero)
        assert (evaluated-expected).applyfunc(sp.expand) == zero
    return len(words)


def clocks():
    f = sp.Matrix([[3, 1, 1], [1, 3, -1], [1, -1, 3]])
    k = sp.diag(1, 1, 2)
    o = sp.Matrix([[1, 2, 0], [2, 0, 0], [0, 0, -1]])
    y = f*k
    x, t, b = y.T*y, y*y.T, f*o*f.inv()
    assert b*t == t*b.T and b != b.T
    for n in (4, 5, 9):
        for r in range(1, n):
            def spatial(a, other):
                return (t**(n-r)*a*t**r*other).trace()
            def kinetic(lag):
                return (x**(n-lag)*o*x**lag*o).trace()
            assert spatial(b.T, b) == kinetic(r+1)
            assert spatial(b, b.T) == kinetic(r-1)
            assert spatial(b, b) == spatial(b.T, b.T) == kinetic(r)
            even, odd = (b+b.T)/2, (b-b.T)/(2*sp.I)
            assert 4*spatial(even, even) == kinetic(r+1)+2*kinetic(r)+kinetic(r-1)
            assert 4*spatial(odd, odd) == kinetic(r+1)-2*kinetic(r)+kinetic(r-1)
            assert spatial(odd, odd) >= 0


if __name__ == "__main__":
    count = inverse_symbols()
    clocks()
    print(f"PASS: {count} exact coherent polynomial inversions, both reflected "
          "clock shifts and both Hermitian source combinations")
