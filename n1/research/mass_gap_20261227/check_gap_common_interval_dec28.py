#!/usr/bin/env python3
"""Finite tests for gap_common_interval_dec28.md (#305).

OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
Use python3 -I -B -W error. Toy data only. No physical input or
existence of a subsequence is tested.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product

counts = Counter()


def check(group, value):
    if not value:
        raise AssertionError(group)
    counts[group] += 1


def bounds():
    # (3) with the target x^(1/4) S_x^(-3/8) represented by t.
    for j, r in product(range(4), range(9)):
        n = 32 * 3**j
        for offset in (F(-1, 5), 0, F(1, 5)):
            t = n * 3**r + offset
            if t >= n:
                b = 1
                while n * b < t:
                    b *= 3
                check("least side", t <= n*b < 3*t)
                check("odd ratio", b % 2 and (b == 1 or n*b//3 < t))
    # (4) in logs with unit log 2. Retain the half at finite cutoff.
    for c, volume in product(range(-9, 10), range(1, 40)):
        check("division", c*volume - 1 >= -(abs(c)+1)*volume)
    check("division loss", -3*4 - 1 < -abs(-3)*4)
    for c, t in product(range(-8, 0), range(1, 9)):
        check("AP determinant", 0*0 - c*t > 0)
        check("AP reversed", 0*0 + c*t < 0)
    # (6) using coefficients of 1 and h in P(h)/A(h).
    for a, p, da, dp, d in product(range(1, 5), range(1, 5), range(-3, 4),
                                    range(-3, 4), (1, 3, 9)):
        r = F(p, a)
        dr = F(dp - r*da, a)
        k = F(398, 399)
        e = (F(da, a) - F(dp, p))/(4*k*d**4)
        check("relative derivative", e == -dr/(4*k*d**4*r))
        check("period power", dp == r*da or d == 1 or e != -dr/(4*k*d**3*r))
    # (8)-(10) normalized by the second radius. Reserve 1/100 for
    # the sum of all center errors, not a separate 1/100 per error.
    for a, b, c in product(range(-8, 9), repeat=3):
        center = F(a, 1600) + F(b, 1600)
        dev = F(c, 32)
        here = F(5, 4)*dev + center
        check("bare half", abs(here) < F(1, 2))
        check("propagation", abs(here) <= F(5, 16) + F(1, 100) < F(1, 3))
        check("one step", F(11, 10)*abs(here) + F(1, 40) <= F(11, 30) + F(1, 40) < F(1, 2))
        check("terminal", abs(F(5, 100)*dev + center) <= F(5, 400) + F(1, 100) < F(1, 40))
    check("uncorrected center", F(5, 400) + 2*F(1, 100) > F(1, 40))


def next_in_class(at_least, m, residue):
    return at_least + (residue - at_least) % m


def schedule():
    # A finite set of progressions models the recurring classes.
    # Keep a nested nonempty subset, leave room for the plateau ramp.
    for seed in range(1, 33):
        moduli = [2, 6, 12, 36, 108]
        tails = {(seed * (j+5) + j*j) % moduli[-1] for j in range(33)}
        start = next_in_class(6 + seed, 2, min(tails))
        tails = {r for r in tails if (r-start) % 2 == 0}
        previous = -1
        for i, k in enumerate(moduli):
            check("nested residue", tails and all((r-start) % k == 0 for r in tails))
            mesh = 4 + 4*i
            check("mesh parity", start >= mesh and 3**(start-mesh) % 2)
            depth = next_in_class(start + k*(i+1), moduli[-1], max(tails))
            check("retained depth", depth > previous and (depth-start) % k == 0)
            check("matched spacing", 3**depth == 3**start * (3**k)**((depth-start)//k))
            previous = depth
            if i+1 == len(moduli):
                continue
            kk = moduli[i+1]
            r = min(tails)
            tails = {t for t in tails if (t-r) % kk == 0}
            onset = depth + k*(seed+2)
            end = next_in_class(onset, kk, r)
            check("ramp margin", end >= onset and (end-depth) % k == 0)
            check("next entrance", end % kk == r % kk and kk % k == 0)
            start = end
    check("incompatible step", {4*i % 6 for i in range(6)}.isdisjoint({1, 3, 5}))
    # One finite intersection and one depth per stage, including
    # coordinates for different displacements and any earlier constraints.
    previous = 0
    for j in range(1, 29):
        mod = 3**j
        n = next_in_class(max(previous+1, j*j + 1), mod, 1)
        for i in range(1, j+1):
            check("common residue", (n-1) % (3**i) == 0)
            check("common onset", n > previous and n > i*i)
            check("joint error", abs(F((-1)**i*i, n)) < F(1, j))
        previous = n


def quotient():
    # Coordinates (v,x,y). The vertical kernel is spanned by
    # (0,s,1). A lift of v=1 is (1,c+hs,h) with h unbounded.
    # The cross product gives the graph normal independently of h.
    for t, n, c0 in product(range(-5, 6), range(2, 21), range(-4, 5)):
        s, c = F(t, 5) + F(1, n), F(c0) - F(1, n)
        h = (-1)**n*n**4
        x, y = c + h*s, h
        normal = (x-y*s, -1, s)
        check("graph quotient", normal == (c, -1, s))
        check("graph convergence", sum((a-b)**2 for a, b in
              zip(normal, (c0, -1, F(t, 5)))) == F(2, n**2))
        # Complement spanned by (1,p). Bad transversality is detected
        # even though the quotient itself has a limit.
        p = F(1, 4)
        cp = (x-s*y)/(1-s*p)
        check("transverse", abs(1-s*p) >= F(5, 8) and abs(cp) <= 8)
        check("same class", (x-cp) == s*(y-cp*p))
        check("detector", cp - s*p*cp == c)
        check("null column", (x+2*s) - s*(y+2) == c)
        check("unbounded lift", abs(y) >= n**2)
    for n in range(2, 60):
        s = 1 - F(1, n)
        check("bad chart", 1/(1-s) == n)
        # The two lifts (1,0) and (n,n) are equivalent modulo
        # (s,1) at this n. At s=1 every vector (x,x) is null.
        check("approaching null", n-1 == s*n and F(1, n) == 1-s)


def pair():
    for b, f, g, c, upper in product((1, 3, 9, 27), range(1, 6), range(1, 6),
                                       range(1, 4), range(1, 5)):
        gamma = F(c, upper*b**8*f*g)
        check("magnetic ratio", gamma*(b**4*f)*(b**4*g) == F(c, upper))
        z = F(upper, 2)
        a = F(c+1)
        check("pair lower", a/z/(b**8*f*g) >= gamma > 0)
        check("period volume", b == 1 or F(c, upper*b**4*f*g) > gamma)
    for b, c in product((1, 3, 9, 27), range(1, 4)):
        v = F(c+1, b**4)
        check("root sign", (+v)**2 == (-v)**2 and v != -v)


if __name__ == "__main__":
    bounds()
    schedule()
    quotient()
    pair()
    print(dict(counts))
    print(sum(counts.values()), "finite checks in", len(counts), "groups")
