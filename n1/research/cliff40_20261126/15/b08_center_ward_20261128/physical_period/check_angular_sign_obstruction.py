"""Exact finite thermal rows for the common-marginal angular sign obstruction."""

from fractions import Fraction as F


def pair(r, plus, minus, gap, period):
    return [r**gap*x + r**(period-gap)*y for x, y in zip(plus, minus)]


def check(period):
    gap = period//3
    atom, base, alpha = F(4, 5), F(3, 5), F(1, 2)
    # Each symmetric Gram is (full square, electric-full, electric square).
    bp = [F(2, 500), F(1, 500), F(3, 500)]
    bm = [F(3, 500), -F(1, 500), F(2, 500)]
    f = alpha*atom**gap
    s = (1/atom-atom)/2
    q = atom**(period-2*gap)
    source = []
    for left, right in ((bp, bm), (bm, bp)):
        below, above = [pair(base, left, right, gap+i, period)[1] for i in (-1, 1)]
        source.append((above-below)/(2*f*s))
    roots = [(u+q*v)/(1-q*q) for u, v in (source, source[::-1])]

    def gram(time, spin, choice):
        matrices = [[F(1), roots[0]+choice, F(4)], [F(2), roots[1]-choice, F(4)]]
        for full, cross, electric in matrices:
            assert full*electric > cross*cross
        first = pair(base, (bp, bm)[spin], (bm, bp)[spin], time, period)
        second = pair(atom, matrices[spin], matrices[1-spin], time, period)
        return [u+alpha*v for u, v in zip(first, second)]

    for time in range(period+1):
        by_choice = []
        for choice in (-1, 0, 1):
            p, m = (gram(time, spin, choice) for spin in (0, 1))
            assert p == gram(period-time, 1, choice)
            by_choice.append([p[0], m[0], p[2], m[2], *[u+v for u, v in zip(p, m)]])
        assert by_choice[0] == by_choice[1] == by_choice[2]
    for choice in (-1, 0, 1):
        p, m = [gram(gap, spin, choice)[0] for spin in (0, 1)]
        derivatives = []
        for spin in (0, 1):
            before, after = [gram(gap+i, spin, choice) for i in (-1, 1)]
            derivatives.append([(later-earlier)/2 for earlier, later in zip(before, after)])
        (dp, ep, _), (dm, em, _) = derivatives
        tau1, tau2 = ep+em, ep-em
        assert tau1 == 0 and tau2 == -2*f*s*(1+q)*choice
        num = (dp-dm)*tau1 - (dp+dm)*tau2
        den = (p-m)*tau2 - (p+m)*tau1
        if choice:
            assert num*choice < 0 and den*choice > 0
        else:
            assert num == den == 0
        assert (p-m)*(dp-dm)-(p+m)*(dp+dm) > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in (18, 21, 24, 27, 30, 33):
        check(n)
    print("Six periods passed every marginal equality, both sign reversals and simultaneous zero.")
