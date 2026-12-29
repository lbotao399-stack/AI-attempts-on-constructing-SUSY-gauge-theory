"""Exact squared readings for complex chiral rows and event restrictions.

A Gaussian integer pair represents a + i*b. Every scaled ket is stored
with a common positive integer denominator. All checks are exact.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import lcm, prod
from pathlib import Path
from random import Random
from runpy import run_path


B = run_path(str(Path(__file__).with_name("check_complete.py")))
N, I, PAIRS, SIGNS = (B[n] for n in ("N", "I", "PAIRS", "ODD"))
CHECKS = 0
ZERO = (0, 0)


def check(value, message):
    global CHECKS
    if not value:
        raise ValueError(message)
    CHECKS += 1


def mul(a, b):
    x, y = a
    r, s = b
    return x*r - y*s, x*s + y*r


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def flip(t, a):
    return a if t == 1 else (-a[0], -a[1])


def mate(x):
    """The next row is conjugate(f) J, so taking two mates gives -f."""
    return tuple((i ^ 1, flip((-1)**i, (z[0], -z[1]))) for i, z in x)


def sample(rng, sigma):
    return sigma, tuple((i, (rng.randint(-1, 1), rng.randint(-1, 1)))
                        for i in I if SIGNS[i//2] == sigma)


def words(rows):
    return tuple(v for _, x in rows for v in (x, mate(x)))


@lru_cache(maxsize=65536)
def exterior(rows):
    if not rows:
        return ((0, (1, 0)),)
    out = {}
    for mask, coeff in exterior(rows[:-1]):
        for i, a in rows[-1]:
            if a == ZERO or mask & (1 << i):
                continue
            sign = (-1)**((mask >> (i+1)).bit_count())
            pos = mask | (1 << i)
            out[pos] = add(out.get(pos, ZERO), flip(sign, mul(coeff, a)))
    return tuple((m, z) for m, z in out.items() if z != ZERO)


def evaluate(w, rows):
    c = ZERO
    for mask, (u, v) in exterior(rows):
        c = add(c, (w[mask]*u, w[mask]*v))
    return c


def sqnorm(z):
    return z[0]**2 + z[1]**2


def subset(seq, bit):
    return tuple(v for i, v in enumerate(seq) if (bit >> i) & 1)


def splits(seq):
    n = 1 << len(seq)
    for m in range(n):
        yield subset(seq, m), subset(seq, n-1-m)


def paid(w, ls, force=()):
    result = 0
    for a, _ in splits(ls):
        p = force + a
        u, v = evaluate(w, words(p))
        u *= prod(-s for s, _ in p)
        check(v == 0 and u >= 0, ("positive signed reading", p, u, v))
        result += u
    return result


def squares(w, ls, singles=(), force=(), tail=()):
    r = words(ls)
    total = 0
    for incoming in product(*[(x, mate(x)) for _, x in singles]):
        head = words(force) + incoming + tail
        for v, _ in splits(r):
            total += sqnorm(evaluate(w, head + v))
    return total


def denominator(w):
    base = lcm(*(v.denominator for v in w))
    return tuple(int(v*base) for v in w), base


def trials():
    rng = Random(6811301)
    for case, d, _ in B["examples"]():
        w0 = B["centre"](B["raw"](B["multiply"](B["C"], d)))
        plus, minus = sample(rng, 1), sample(rng, -1)
        z, t = sample(rng, 1), sample(rng, -1)
        for mass in (Q(0), Q(1, 5), Q(2, 3), Q(1)):
            unscaled = B["insert"](w0, mass)
            w, q = denominator(unscaled)
            ph = B["centre"](B["raw"](B["linear"](B["multiply"](B["C"], d),
                                                      B["C"], mass)))
            scaled, r = denominator(ph)
            yield case, mass, w, q, scaled, r, plus, minus, z, t


def main():
    strict = repeated = singular = 0
    events = []
    for case, mass, w, q, ph, r, plus, minus, z, t in trials():
        obs = (plus, minus)
        for ls in ((), obs, (z, plus), (plus, plus)):
            full = squares(w, ls)
            p = paid(w, ls)
            check(w[0]**2 <= full <= p*p, "whole retained vector")
            check(squares(ph, ls)*q*q <= full*r*r, "rescaling decreases the norm")
            strict += int(mass > 0 and full < p*p)
            singular += int(not mass and not w[0] and full > 0)
            for x in (plus, minus, z):
                y = x[1]
                a = squares(w, ls, tail=(y,))
                b = squares(w, ls, tail=(mate(y),))
                check(a == b, "mate occupations")
                u = paid(w, (x,)+ls)
                check(a <= p*(u-p), "one prescribed slot")
                check(full + b <= p*u, "empty first slot")
                check((squares(ph, ls) + squares(ph, ls, tail=(mate(y),)))*q*q <= p*u*r*r,
                      "actual exterior direction")
                d = squares(w, (x, x)+ls)
                e = squares(w, (x,)+ls)
                f = squares(w, ls, force=(x,))
                check(d + full == 2*(e+f), "repeated output identity")
                repeated += int(f != 0)
            for j in ((z,), (z, t), (z, t, plus), (z, z), (t, minus)):
                s = squares(w, ls, j)
                pairs = [paid(w, ls, a)*paid(w, ls, b) for a, b in splits(j)]
                if not mass:
                    check(s == sum(pairs), "zero-mass mixed equality")
                    for forced in ((plus,), (minus, z), (t, t)):
                        value = squares(w, ls, j, forced)
                        rhs = sum(paid(w, ls, a+forced)*paid(w, ls, b+forced)
                                  for a, b in splits(j))
                        check(value == rhs, "mixed equality with compulsory pairs")
                # Lower rational enclosure of the split sum. At equality the
                # independent diagonal lower bound also works for irrational roots.
                check(s <= sum(pairs) or root_bound(s, pairs), "split sum")
                check(squares(ph, ls, j)*q*q <= s*r*r, "physical mixed scaling")
        events.append((Q(paid(w, obs), q), Q(paid(w, obs, (z,)), q),
                       Q(squares(w, obs, tail=(z[1],)), q*q)))
    for k in range(1, 9):
        small = [e for i, e in enumerate(events) if (i*k + 1) % 11 < k]
        for reverse in (False, True):
            group = list(reversed(small)) if reverse else small
            weights = [Q((i+1)**2, 10+k) for i in range(len(group))]
            x, y, z = (sum(weight*f[j] for f, weight in zip(group, weights)) for j in range(3))
            # Cauchy in the exact positive weights for every pair of histories.
            for i, (a, b, s) in enumerate(group):
                for c, d, u in group[:i+1]:
                    check(4*s*u <= (a*d+c*b)**2, "same event on both factors")
            check(z >= 0 and x*y >= 0, "positive restricted sums")
    check(strict > 0, "a massive equality would be false")
    check(singular > 0, "saturated coefficients are retained")
    check(repeated > 0, "second difference is nontrivial")
    print("PASS", CHECKS, "exact complex-row, occurrence and restricted readings,",
          strict, "strict massive inequalities,", singular, "saturated vectors")


def root_bound(s, pairs):
    from math import isqrt
    unit = 1 << 100
    return s*unit**2 <= sum(isqrt(v*unit**2) for v in pairs)**2


if __name__ == "__main__":
    main()
