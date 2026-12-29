#!/usr/bin/env python3
"""Rational arithmetic for the response, joint bounds and two-pole examples."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from pathlib import Path
import runpy
from random import Random

COUNTS = Counter()
RNG = Random(1649305)
OLD = runpy.run_path(str(Path(__file__).resolve().parents[1] / "PositiveHistory/check_exact.py"))
mm, tr, mv, dot, norm2, add, diagonal, block, combine, top = (
    OLD[k] for k in "mm transpose mv dot norm2 add diagonal block_diag combine top".split())


def check(group, ok):
    if not ok:
        raise AssertionError(group)
    COUNTS[group] += 1


def response():
    for den in range(1, 12):
        r = Q(1, den)
        rho = r*r
        for order in range(13):
            for _ in range(9):
                u = [Q(RNG.randrange(-30, 31), 40*(order+1)) for _ in range(order)]
                T = sum(v*rho**(j+2) for j, v in enumerate(u))
                A = sum(abs(v)*r**(j+2) for j, v in enumerate(u))
                check("absolute Taylor tail", abs(T) <= rho*A and A <= 1)
                B = Q(RNG.randint(2, 20), 2)
                Z = Q(RNG.randint(1, 30), 2)
                D = B*Q(RNG.randrange(1, 5), 4)
                check("vacuum division", (rho*D+T)/Z <= 2*rho*(B+1))


def cell_bounds():
    """Expand all assignments before grouping. Both slots may use one height."""
    for r in range(2, 8):
        for _ in range(7):
            m = Q(1, RNG.randint(2, 24))
            S = (Q(0), Q(3, 5), Q(4, 5))
            L = Q(RNG.randint(1, 11), 3)
            X = [[Q(RNG.randint(-4, 4), 5)/(m+c) for c in S] for _ in range(r)]
            weights = [min(1, L*c) for c in S]
            I = tuple(combinations(range(r), 2))
            X1 = [sum(map(abs, row)) for row in X]
            X2 = [sum(abs(v)*b for v, b in zip(row, weights, strict=True)) for row in X]
            A, B = [Q(0)]*len(I), defaultdict(int)
            high = max(X2)
            for f in product(range(len(S)), repeat=r):
                ordered = sorted(range(r), key=lambda j: (S[f[j]], j))
                max_weight = prod(weights[f[j]] for j in ordered[2:])
                price = prod(X[j][f[j]] for j in range(r))
                direct = [prod(weights[f[j]] for j in range(r) if j not in pair) for pair in I]
                check("two smallest", max_weight == max(direct))
                for k in range(len(I)):
                    A[k] += abs(price)*direct[k]
                b = (len(set(f)), sum(f) % 4, f[0] == f[-1])
                B[b] += (-1)**sum(j*v for j, v in enumerate(f))*max_weight*price
            for a, (i, j) in zip(A, I, strict=True):
                rest = prod(X2[k] for k in range(r) if k not in (i, j))
                check("exact factorization", a == X1[i]*X1[j]*rest)
                check("two free sum", a <= X1[i]*X1[j]*high**(r-2))
            check("joint cells", sum(map(abs, B.values())) <= sum(A))


def blocks(h, m):
    """Two real quaternionic four-dimensional blocks, in the source frame."""
    eye = diagonal([1]*4)
    j = ((0, 0, 1, 0), (0, 0, 0, 1), (-1, 0, 0, 0), (0, -1, 0, 0))
    C = ((0, -1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (0, 0, -1, 0))
    check("charge", mm(tr(C), C) == eye and mm(j, tr(j)) == eye)
    Ds, Ks, invs, vac = [], [], [], Q(1)
    for t in (h, 2*h):
        D = combine(t*t/(1+t*t), eye, t/(1+t*t), j)
        A = combine(m, eye, 1-m, D)
        c2 = t*t/(1+t*t)
        d2 = c2 + m*m*(1-c2)
        check("normal circle", mm(D, tr(D)) == mm(tr(D), D) ==
              combine(Q(1, 2), D, Q(1, 2), tr(D)))
        check("mass energy", mm(A, tr(A)) == diagonal([d2]*4))
        inv = combine(1/d2, tr(A), 0, eye)
        K = mm(combine(1, eye, -1, D), inv)
        check("center identity", K == combine(m/(m*m+t*t), eye, -t/(m*m+t*t), j))
        check("raw inverse", inv == combine(1, eye, 1-m, K))
        check("positive reading", K[0][0] == m*norm2(K[0]))
        check("bare height", c2 <= d2 and (t > 1 or t*t/4 <= c2 <= t*t))
        Ds.append(mm(C, A))
        Ks.append(K)
        invs.append(inv)
        vac *= d2
    majorana = block(Ds)
    check("one true Pfaffian", top(majorana, ()) == vac)
    return majorana, block(Ks), block(invs), block([tr(C)]*2), vac


def test_example(broot, z, m, mass, rare):
    b, h = broot**2, broot**2*z
    A, K, inv, j, vac = blocks(h, m)
    scale = mass*broot
    ratio = (4*h*h+m*m)/(2*(h*h+m*m))
    v = (scale, 0, 0, 0, scale, 0, 0, 0)
    u = (0, 0, 0, scale, 0, 0, 0, -ratio*scale)
    # Original field order u,v gives v inv C^{-1} u^T.
    raw, centered = mm(inv, j), mm(K, j)
    marks = []
    for q in (0, 1):
        part = tuple(x if i//4 == q else 0 for i, x in enumerate(u))
        mark = dot(v, mv(raw, part))
        marks.append(mark)
        check("ordered exterior sign", top(A, (part, v)) == vac*mark)
        check("opposite centered", mark == (1-m)*dot(v, mv(centered, part)))
    check("exact cancellation", marks[0] == -marks[1] and top(A, (u, v)) == 0)
    check("size of one mark", marks[0] == (1-m)*scale**2*h/(m*m+h*h))
    check("row cap", norm2(v) <= 5*scale**2 and norm2(u) <= 5*scale**2)
    for row in (v, u):
        x = mv(tr(inv), row)
        check("second inverse moment", b*(rare*norm2(x)+(1-rare)*norm2(row)) <= 12)
        check("row conversion", norm2(x) == norm2(row)+(1-m*m)*norm2(mv(tr(K), row)))
        for power in range(1, 6):
            rate = Q(power, 3)
            for i in (0, 1):
                t = (i+1)*h
                ss = t*t/(1+t*t)
                check("projected forward price", ss*norm2(x[4*i:4*i+4]) <= norm2(row[4*i:4*i+4]))
                check("bounded mask", min(1, rate**2*ss)*norm2(x[4*i:4*i+4]) <=
                      rate**2*norm2(row[4*i:4*i+4]))
    # Complete output includes the two charge partners. Check every entry.
    J = block([((0, 1), (-1, 0))]*4)
    rows = [v, mv(tr(J), v), u, mv(tr(J), u)]
    for i, x in enumerate(rows):
        for k, y in enumerate(rows):
            val = dot(x, mv(centered, y))
            if i//2 != k//2:
                check("all cross entries cancel", val == 0)
            check("bounded uncut output", abs(val) <= 5*scale**2*m/(h*h))
    price = sum(map(abs, marks))
    for r in range(1, 9):
        # A single vacuum per draw and a single matching of r independent copies.
        denom = rare/vac**r + 1-rare
        bad = (rare/vac**r)/denom
        good = (1-rare)/denom
        check("normalized single vacuum", bad*vac**r/(bad*vac**r+good) == rare)
        costs = [prod(key) for key in product(marks, repeat=r)]
        check("absolute choices", sum(map(abs, costs)) == price**r and sum(costs) == 0)
        if z <= 1 and r >= 2:
            # Rational mask z/2 lies below the actual min(1,c/b) at both poles.
            check("inside mask", (z/2)**2 <= h*h/((1+h*h)*b*b))
            value = rare*price**r*(z/2)**(r-2)
            check("endpoint rare mass", Q(1, 2)**(2*r-2) <= value <= 4)
            if r >= 3:
                check("third free line", rare*price**r*(z/2)**(r-3) >= Q(1, 2)**(2*r-3)/z)
        if z >= 2:
            check("interior growth", price >= z/2)
    return price


def sharpness():
    for k in range(2, 17):
        z = Q(1, 2**k)
        b0 = Q(1, 3**k)
        test_example(b0, z, b0**2*z**4, Q(1), z*z)
        test_example(b0, Q(k), b0**2*z**4, Q(k), Q(1))


def main():
    response()
    cell_bounds()
    sharpness()
    for name, number in sorted(COUNTS.items()):
        print(name, number)
    print("PASS", sum(COUNTS.values()), "rational checks")


if __name__ == "__main__":
    main()
