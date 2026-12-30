"""Exact finite checks for obstruction.md, using only the standard library."""
from collections import Counter
from fractions import Fraction as R
from itertools import combinations, combinations_with_replacement, product
from math import prod


def four_ap_flat():
    # Actual side-two flat adjoint backgrounds. Each outgoing wrap has a
    # quaternion lift I^a J^b. The binary flux corrects its commutators.
    # An AP times adjoint character gives two momenta 0,pi or +/-pi/2.
    signed = Counter()
    classes = {}
    for a, b in product(range(16), repeat=2):
        bits = tuple(((a >> i & 1)*(b >> j & 1) ^
                      (a >> j & 1)*(b >> i & 1))
                     for i, j in combinations(range(4), 2))
        ab, ac, ad, bc, bd, cd = bits
        assert (ab*cd-ac*bd+ad*bc) % 2 == 0
        zeros = 0
        for char in (b, a, a ^ b):
            for p in product((0, 1), repeat=4):
                # W= -1 + sum(1-cos); v = sum(sin^2).
                v = 4-char.bit_count()
                W = -1 + v + 2*sum(p[i] for i in range(4) if char >> i & 1)
                assert W*W + v >= 1
                if W < 0:
                    assert v == 0 and char == 15 and not any(p)
                    zeros += 4
                # Otherwise the squared overlap singular value is >= 1/2.
        signed[zeros] += 1
        classes.setdefault(bits, set()).add(zeros)
    assert len(classes) == 36 and signed == {0: 211, 4: 42, 8: 3}
    return dict(signed)


def spectra():
    # Algebraic multiplicities and rational floors. Unit slots complete
    # both chirality dimensions; these lists need not be lattice spectra.
    K, upper = 12, R(1, 8)
    cases = soft = counts = 0
    for s in range(7):
        h, r = s % 2, s % 2 + 2
        for j in range(-s, s+1, 2):  # j=chi*nu/2
            z = s-j
            for k in range((K-s-abs(j))//2+1):
                for blocks in combinations_with_replacement(
                        (R(1, 128), R(1, 32), R(1, 8), R(3, 5)), k):
                    skew = [0]*s + [x for x in blocks for _ in range(2)]
                    skew += [1]*(K-len(skew))
                    comp = [0]*z + [x*x for x in blocks for _ in range(2)]
                    comp += [1]*(K-len(comp))
                    det0 = prod(max(x, upper**2) for x in comp)
                    clip0 = prod(max(x, upper) for x in skew)
                    for y in (R(1, 128), R(1, 64), R(1, 32), R(1, 16)):
                        clip = prod(max(x, y) for x in skew)
                        n = sum(x <= y for x in skew)
                        assert clip**2 == y**(2*j)*prod(max(x, y*y) for x in comp)
                        assert clip <= (y/upper)**n*clip0
                        if j == r:
                            assert n >= r and (n-r) % 2 == 0
                            assert (n-r)*clip <= 2*(y/upper)**(r+2)*clip0
                            counts += 1
                        if abs(j) == h and n >= r:
                            q = (r-j)//2
                            assert q in (1, 2)
                            assert clip**2 <= y**(2*r)*upper**(-4*q)*det0
                            soft += 1
                        cases += 1
    assert soft and counts
    return cases, soft, counts


def box(l):
    # Variable edges incident to interior vertices, temporal direction 3.
    pts = list(product(range(l+1), repeat=4))
    def shift(x, i, t):
        return tuple(v+t if a == i else v for a, v in enumerate(x))

    def interior(x):
        return all(0 < v < l for v in x)

    variable = {(x, i) for x in pts for i in range(4)
                if x[i] < l and (interior(x) or interior(shift(x, i, 1)))}
    forest = {(x, 3) for x, i in variable if i == 3 and x[3] < l-1}
    assert len(variable) == 4*l*(l-1)**3
    assert len(forest) == (l-1)**4
    free = variable-forest
    faces = set()
    for axis, i in ((3, 0), (3, 1), (3, 2), (0, 3)):
        for x, j in sorted(list(free), key=lambda e: e[0][axis]):
            if j != i:
                continue
            assert x[axis] > 0
            w = shift(x, axis, -1)
            p = frozenset(((w, i), (x, i), (w, axis), (shift(w, i, 1), axis)))
            assert p & free == {(x, i)} and p not in faces
            faces.add(p)
            free.remove((x, i))
    assert not free and len(faces) == (3*l+1)*(l-1)**3
    return len(faces)


if __name__ == "__main__":
    assert 3*R(48, 25)-2 == R(94, 25)
    assert 3*(4-1) == 9
    print("PASS side-two AP flat complex zeros", four_ap_flat())
    print("PASS X5 and floor bounds (all, minimal soft, protected)", spectra())
    print("PASS Dirichlet Haar pivots", [box(l) for l in range(2, 7)])
