#!/usr/bin/env python3
"""Finite diagnostics of N1–N7. These real matrices are not gauge samples."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def sparse_class():
    for n in (4, 6):
        sites = list(product(range(n), repeat=4))
        selected = {(s, 0): 0 for s in sites if all(v % 2 == 0 for v in s[1:])}
        for s in sites:
            def plus(i):
                u = list(s)
                u[i] = (u[i] + 1) % n
                return tuple(u)
            for i in range(4):
                for j in range(i):
                    face = {(s, i), (plus(i), j), (s, j), (plus(j), i)}
                    hit = face.intersection(selected)
                    assert len(hit) <= 1
                    for edge in hit:
                        selected[edge] += 1
        assert len(selected) == n**4 // 8 and set(selected.values()) == {6}


def frequencies():
    # Exact real Laurent polynomials, using even sine powers.
    # cos² has coefficients [1,2,1]/4 on -2,0,2, sin² has [-1,2,-1]/4.
    for n in range(1, 5):
        zero = (0,) * n
        def step(poly, j, sign):
            out = {}
            for vec, coef in poly.items():
                for k, mag in ((-2, sign), (0, 2), (2, sign)):
                    u = list(vec)
                    u[j] += k
                    key = tuple(u)
                    out[key] = out.get(key, F()) + coef * F(mag, 4)
            return out
        # p = 1 + sum_j (j+1) x_j² + 3 prod x_j², deg d=2n.
        terms = [((0,)*n, 1), ((1,)*n, 3)]
        for j in range(n):
            terms.append((tuple(int(i == j) for i in range(n)), j+1))
        result = {}
        for powers, weight in terms:
            p = {zero: F(weight)}
            for j, degree in enumerate(powers):
                for _ in range(degree):
                    p = step(p, j, -1)
                p = step(p, j, 1)
            for w, c in p.items():
                result[w] = result.get(w, F()) + c
        assert sum(result.values()) == 1
        assert max(sum(map(abs, w)) for w in result) <= 2*n+2*n
        assert len(result) <= 2**n * comb(5*n, n)
        # g >= 0 here, so each coefficient is bounded by its constant term.
        assert max(map(abs, result.values())) <= result[zero]
        z = sum(2**k * comb(n, k) * comb(4*n, k) for k in range(n+1))
        assert len(result) <= z <= 2**n*comb(5*n, n)


def determinant(a):
    if not a:
        return F(1)
    return sum((-1)**j*x*determinant([r[:j]+r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]))


def minor():
    # Two identical copies of D. Initial D is diagonal, new D = L diag(s) R^T.
    # Check the squared skew-pair ratio, including empty high block and ties.
    t = F(1, 3)
    l = [[F(3, 5), F(-4, 5), 0], [F(4, 5), F(3, 5), 0], [0, 0, 1]]
    r = [[1, 0, 0], [0, F(5, 13), F(12, 13)], [0, F(-12, 13), F(5, 13)]]
    assert determinant(l) == determinant(r) == 1
    def clip(heights):
        return prod(max(t, v) for v in heights)
    choices = [F(0), t, F(1, 2), F(1)]
    hits = 0
    for heights in product(choices, repeat=3):
        new = [[sum(l[i][k]*heights[k]*r[j][k] for k in range(3))
                for j in range(3)] for i in range(3)]
        for old in product(choices, repeat=3):
            high = [i for i, v in enumerate(old) if v > t]
            block = [[new[i][j]/old[i] for j in high] for i in high]
            assert determinant(block)**2 <= (clip(heights)/clip(old))**2
            hits += 1
    return hits


def exponents():
    for l_decay, expected in ((F(0), F(2)), (F(1, 2), F(1))):
        assert 4 - 2*(1+l_decay) == expected
    for e in range(121):
        d = F(e, 120*120)
        assert 4*d*d*(1-d*d/4) >= 3*d*d
    for n in range(3, 21, 3):
        a = F(1, 7)
        eta = a**n
        assert (F(1, 5)*a)**n/eta == F(1, 5)**n


if __name__ == "__main__":
    sparse_class()
    frequencies()
    exponents()
    print("N1-N7 sparse stars, trigonometric support, exponents and retention passed")
    print("Exact high-slot minor tests passed", minor())

def shell_and_stop():
    import sympy as s
    # Noncommuting nearest-neighbor matrix and its local change,
    # proving containment in the forced shell span in rational examples.
    n = 18
    a = s.zeros(n)
    for u in range(n):
        a[u, u] = u % 4
        a[u, (u+1) % n] = a[(u+1) % n, u] = (-1 if u==n-1 else 1)*(u%3+1)
    b = a.copy()
    b[8, 9] = b[9, 8] = -3
    assert a*b!=b*a
    span = s.eye(n)[:,6:12]
    shell = s.eye(n)[:,[5,12]]
    for k in range(1,9):
        diff = b**k - a**k
        assert span.row_join(diff).rank()==span.rank()<=6+2*(k-1)
        span = span.row_join(shell)
        shell = b*shell
    # Powers in the new threshold and the first usable stopping scale.
    for j in range(1,8):
        beta = 2**(6*j)
        assert (2**(4*j))**6 == beta**4 and (2**(5*j))**6 == beta**5
        for p in (F(3,4),F(1),F(3,2)):
            k = next(k for k in range(6*j+1) if 2*p*k >= 6*j)
            assert 8*p*k >= 24*j
        for r in range(2**(4*j),beta+1,2**(4*j)):
            assert r**4 * F(r,beta**2)**2 == F(r**6,beta**4)
            assert (r**4+beta*r**3)*beta <= 2*r**4*F(beta**2,r)
    print("N8-N9 shell powers and L17 stops", 8, 21)


if __name__ == "__main__":
    shell_and_stop()
