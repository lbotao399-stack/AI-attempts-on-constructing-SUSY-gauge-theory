#!/usr/bin/env python3
"""Exact checks for November (118.3), (118.5), (118.12)–(118.17).

Run python3 -I -B paper/check_transfer.py. The colorings, stencils and Fock
spaces used here are finite examples. See the linked calculations in README.md
for the proofs with quantified periods, ratios and thresholds.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb

import sympy as sp


@lru_cache(None)
def weight(word, cyclic=False):
    n = len(word)
    if not n:
        return 1
    if any(x == y for x, y in zip(word, word[1:])):
        return 0
    if cyclic and word[0] == word[-1]:
        return 0
    if cyclic and n == 2:
        return 2
    return sum(weight(word[:j]+word[j+1:], cyclic) for j in range(n))


def check_deletion():
    colors = range(4)
    for n in range(7):
        for word in product(colors, repeat=n):
            if n:
                assert sum(weight((b,)+word, True) for b in colors) == 6*weight(word)
            for j in range(n+1):
                x, y = word[:j], word[j:]
                assert sum(weight(x+(b,)+y) for b in colors) == 2*comb(n+2, j+1)*weight(x)*weight(y)

    # The pairs (0,1) and (3,4) on a six-cycle are separated across both gaps.
    joint, left, right = Counter(), Counter(), Counter()
    for word in product(colors, repeat=6):
        x, y = word[:2], word[3:5]
        w = weight(word, True)
        joint[x, y] += w
        left[x] += w
        right[y] += w
    total = sum(joint.values())
    assert total > 0 and all(joint[x, y]*total == left[x]*right[y] for x in left for y in right)


def check_free_symbol():
    x, y, z, t, D, A, u, r, q = sp.symbols("x y z t D A u r q")
    # u, r and q stand here for u.u, d.u and omega-k, with d.d = D*q.
    H = D*(1+u)+2*A*r + A**2*q
    assert sp.expand(D**2*(1+u)+2*D*A*r+A**2*D*q-D*H) == 0
    axes = (x, y, z, t)
    assert sp.expand((sum(axes)-1)**2 + sum(2*s-s**2 for s in axes)
                     - 1 - 2*sum(a*b for i, a in enumerate(axes) for b in axes[:i])) == 0
    s = sum(v**2 for v in axes)
    assert sp.expand((1-s)**2+4*s-(1+s)**2) == 0
    for L in (1, 3, 5, 15, 225):
        twos = {i: L-abs(i) for i in range(1-L, L)}
        counts = Counter()
        for i, a in twos.items():
            for j, b in twos.items():
                counts[i+j] += a*b
        assert sum(counts.values()) == L**4
        assert counts[0] == L*(2*L**2+1)//3
        assert counts[L] == counts[-L] == L*(L**2-1)//6
        assert (counts[0]-2*counts[L])*3 == L*(L**2+2)
        assert 4*(2*L**2+1)-5*(L**2-1) >= 3*L**2
        for offset in range(-(L//2), L//2+1):
            allowed = [(offset+m)//L for m, count in counts.items() if count and (offset+m) % L == 0]
            assert max(map(abs, allowed)) <= 2


def exterior(matrix):
    # Coefficient of each ordered output wedge by the corresponding minor.
    def subset(k):
        return [i for i in range(matrix.rows) if (k >> i) & 1]

    def entry(i, j):
        rows, cols = subset(i), subset(j)
        return matrix.extract(rows, cols).det() if len(rows) == len(cols) else 0

    return sp.Matrix(2**matrix.rows, 2**matrix.rows, entry)


def create(v):
    n = len(v)
    op = sp.zeros(2**n)
    for j, a in enumerate(v):
        for k in range(2**n):
            if not (k >> j) & 1:
                op[k | (1 << j), k] = a*(-1)**(k % (1 << j)).bit_count()
    return op


def check_fock():
    # Plus slots 0,1. Keep 0 and 2. Discarded plus slot 1 starts occupied.
    plus, minus = sp.eye(2)[:, 0], sp.eye(2)[:, 1]
    I = sp.eye(4).extract(range(4), [0, 2])
    P = sp.diag(1, 1, 0, 0)
    B = sp.diag(sp.Matrix([[1+sp.I, 2], [1, 2-sp.I]]), sp.Matrix([[1, sp.I], [2, 3]]))
    R = B.inv()*P + B.H*(sp.eye(4)-P)
    assert R.inv()*P == B*P and R.H*(sp.eye(4)-P) == B*(sp.eye(4)-P)
    J = sp.zeros(16, 4)
    for k in range(4):
        v = sp.eye(16)[:, 2]
        for i in (1, 0):
            if (k >> i) & 1:
                v = create(I[:, i])*v
        J[:, k] = v
    assert J.H*J == sp.eye(4)
    # A unitary relabeling with a nonreal phase makes the bra conjugation detectable.
    pi = sp.eye(4).extract([1, 0, 3, 2], range(4))*sp.diag(-sp.I, 1, 1, 1)
    assert pi.H*pi == sp.eye(4)
    fine, coarse = sp.eye(16)[:, 3], sp.eye(4)[:, 1]
    phase = sp.I
    assert exterior(pi)*fine == phase*J*coarse
    expD = sp.diag(2, sp.Rational(1, 2))
    normal = exterior(expD.inv())
    normal = normal/(coarse.H*normal*coarse)[0]
    det = R[:2, :2].det()
    C = (normal*J.H*exterior(R)*exterior(pi)/(phase*det)).applyfunc(sp.simplify)
    assert coarse.H*C == fine.H
    assert coarse.H*(C*phase/phase.conjugate()) == -fine.H
    up, down = (2+sp.I)*plus, (1-3*sp.I)*minus
    f_up = create(pi.inv()*B*I*expD*up)
    f_down = create(pi.inv()*B*I*expD.inv()*down).H
    unit = sp.eye(16)
    # Matrix equality checks every incoming ket, including all zero-overlap basis kets.
    assert (create(up)*C-C*f_up).applyfunc(sp.expand).is_zero_matrix
    assert (create(down).H*C-C*f_down).applyfunc(sp.expand).is_zero_matrix
    assert (f_up*f_down+f_down*f_up).applyfunc(sp.expand).is_zero_matrix
    for obs, pulled in [(sp.eye(4), unit), (create(up)*create(down).H, f_up*f_down),
                        (create(down).H*create(up), f_down*f_up)]:
        assert (coarse.H*obs*C-fine.H*pulled).applyfunc(sp.expand).is_zero_matrix


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are checked.")
    for check in [check_deletion, check_free_symbol, check_fock]:
        check()
        print(f"PASS {check.__name__}")
