#!/usr/bin/env python3
"""Finite checks for gap_physical_denominator_dec28.md under #305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Run with python3 -I -B -W error. Exact rational arithmetic only.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


COUNTS = Counter()


def check(field, statement):
    if not statement:
        raise AssertionError(field)
    COUNTS[field] += 1


def volumes():
    # These are arbitrary finite pressure derivatives per site.
    # They include a nonzero common scalar on every level.
    for L, idx, little, N in product((3, 9, 27), range(1, 7), range(4), range(1, 7)):
        if idx < little:
            continue
        vi, vb = 3**(4*idx), 3**(4*little)
        sides = [96 * L**s for s in range(N+1)]
        scalars = [F((-1)**s * (7*s+5), (1+s)**2) for s in range(N+1)]
        ua = sum(vi*n**4*u for n, u in zip(sides, scalars))
        up = sum(vb*n**4*u for n, u in zip(sides, scalars))
        check("per-root transport", up == F(vb, vi)*ua)
        check("six plaquettes", F(6*vi*sides[-1]**4, vi) ==
              F(6*vb*sides[-1]**4, vb))
        if idx > little:
            check("full-volume copy fails", ua/vb != ua/vi)
        for s in range(N+1):
            check("intermediate density", F(vi*sides[0]**4, vi*sides[s]**4)
                  == F(1, L**(4*s)))
            check("observing scale", sum(F(1, L**(4*(s-j))) for j in range(s))
                  == F(1-F(1, L**(4*s)), L**4-1))


def derivative():
    # Prescribe four diagonal stress readings and solve the two
    # plaquette equations. Differentiate the compensated ratio with
    # the order A minus P. The inserted functional uses P minus A.
    for i, j, k, m, a, c in product(range(1, 6), range(4), (3, 5),
                                    range(-3, 4), (1, 2, 5), (-11, 19)):
        if j > i:
            continue
        va, vp = 3**(4*i), 3**(4*j)
        beta = F(399+(m % 3)-1, 399)
        energy = F(-m, a)
        kap = k*beta
        trace_a = F((i-3)*(j+2), 13)
        trace_p = trace_a+4*energy
        pla = va*(c-kap*trace_a)/(-beta)
        plp = vp*(c-kap*trace_p)/(-beta)
        common = 6*(96*9**k)**4
        u = F(c*va, i+1)
        large = beta*(common*va-pla)-u
        small = beta*(common*vp-plp)-u*F(vp, va)
        df = large/va-small/vp
        check("pressure sign", df == 4*kap*energy)
        check("insertion sign", -df == -beta*(plp/vp-pla/va))
        check("deficit derivative", -large/va == -(4*kap*energy+small/vp))
        if m:
            check("opposite sign rejected", df != -4*kap*energy)
            check("missing trace rejected", df != kap*energy)
        if i != j and m:
            wrong = (beta*(common*vp-plp)-u)/vp
            check("wrong compensation fails", large/va-wrong != df)
            check("wrong volume normalization fails", (small-large)/va != -df)


def recursions():
    # Check the full emitted scalar sum against the iterated majorant.
    for N, power, base in product(range(1, 9), range(1, 5), (2, 3)):
        T = [8*base**j for j in range(N+1)]
        B = [2**(j+1) for j in range(N+1)]
        cost = [F(2)**(power*j-2*(N-j)) for j in range(N+1)] + [F(0)]
        source = [F(cost[t]+cost[t+1], 2**T[t]) for t in range(N+1)]
        per = [3**(4*t) for t in range(N+1)]
        unseen = F(0)
        total = F(0)
        for s in reversed(range(N+1)):
            unseen = B[s]*(unseen+source[s])
            check("single input recursion", unseen == sum(
                prod(B[s:t+1])*source[t] for t in range(s, N+1)))
            total += per[s]*unseen
        exact = sum(per[s]*prod(B[s:t+1])*source[t]
                    for t in range(N+1) for s in range(t+1))
        majorant = sum(sum(per[:t+1])*prod(1+x for x in B[:t+1])**2*source[t]
                       for t in range(N+1))
        check("reindex affected levels", exact == total)
        check("cumulative root majorant", total <= majorant)
        check("terminal arrays", unseen <= majorant)
        check("cover ratio", all(sum(T[:t+1]) <= 2*T[t] for t in range(N+1)))

    for q in range(1, 45):
        for s in range(q+1):
            # All exponents in L, ignoring the fixed polynomial.
            count = 4*(q-s)
            single = -F(29, 10)*(q-s)
            overlap = count+2*single
            check("both labels", overlap == -F(9, 5)*(q-s))
            if s < q:
                check("one factor insufficient", count+single > 0)
            for gain in (F(1, 3), F(9, 5)):
                check("fixed-level limit", F(q, 50)-gain*(q-s)
                      == F(s, 50)-(gain-F(1, 50))*(q-s))
                check("summable envelope", F(q, 50)-gain*(q-s) <= F(s, 50))


def two_inputs():
    # Near cancellation between the joint mark and a single subtraction.
    # The two incoming singles can both have nonzero errors.
    for step, a, b in product(range(1, 32), range(-4, 5), range(-5, 4)):
        x, y = F(a, 2**step), F(b, 3**step)
        h = (a+x)*(b+y)-a*b
        check("two incoming differences", h == x*(b+y)+a*y)
        check("bilinear loss", abs(h) <= abs(x)*(abs(b)+abs(y))+abs(a)*abs(y))
        leading, difference = F(5**step, 7), F(1, 5**step)
        update = (a+b)*(leading+difference)+(a+x)*(b+y)-(a+b)*leading
        check("common linear step", update == (a+b)*difference+a*b+h)
        if a*b:
            check("dropping a singleton fails", x*b != h)


def variation():
    # A ratio can be positive and constant with a common real zero.
    # For the squared distance to the zero the integrated log cost on
    # consecutive dyadic intervals (in units log 2) stays positive.
    for v in (1, 81, 6561):
        previous = F(1)
        length = F(0)
        for j in range(1, 47):
            value = F(1, 4**j)
            check("common zero invisible in ratio", value/(2*value) == F(1, 2))
            check("reference fails lower bound", value < previous)
            check("dyadic log increments", previous/value == 4)
            previous = value
            length += F(2, v)
            check("unbounded variation", length == F(2*j, v))
    for size, shift in product(range(1, 40), range(7)):
        h = [F((s*s+shift*17) % 13, s+1) for s in range(size)]
        norm = sum(abs(y-x) for x, y in zip(h, h[1:]))
        check("anchor plus variation", max(h) <= min(h)+norm)


if __name__ == "__main__":
    for run in (volumes, derivative, recursions, two_inputs, variation):
        run()
    print(f"{sum(COUNTS.values()):,} finite checks across {len(COUNTS)} groups")
    print("No test of the lifted estimates, analytic limits or mass gap.")
