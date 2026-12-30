#!/usr/bin/env python3
"""Independent finite checks of the pressure, contact, and fixed-count formulas."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod, ceil
from random import Random

checks = Counter()
rng = Random(3051787)


def check(name, ok):
    if not ok:
        raise AssertionError((name, checks))
    checks[name] += 1


# Complex rationals. The exterior calculation uses the original row order.
O, E, I = (0, 0), (1, 0), (0, 1)


def plus(z, w):
    return z[0] + w[0], z[1] + w[1]


def scale(c, z):
    return c * z[0], c * z[1]


def mul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def conj(z):
    return z[0], -z[1]


def norm2(z):
    return z[0]**2 + z[1]**2


def adj(rows):
    return [list(map(conj, r)) for r in zip(*rows)]


def times(x, y):
    def dot(r, s):
        z = O
        for a, b in zip(r, s, strict=True):
            z = plus(z, mul(a, b))
        return z
    cols = list(zip(*y))
    return [[dot(r, s) for s in cols] for r in x]


def eye(n):
    return [[E if i == j else O for j in range(n)] for i in range(n)]


def row(c, v):
    return [scale(c, z) for z in v]


def length2(r):
    return sum(map(norm2, r))


def unitary(n, real=False):
    u = eye(n)
    for _ in range(2*n):
        i, j = rng.sample(range(n), 2)
        p = rng.choice([E, (-1, 0)] if real else [E, I, (-1, 0), (0, -1)])
        v, w = u[i], u[j]
        u[i] = [plus(scale(Q(3, 5), a), scale(Q(4, 5), mul(p, b))) for a, b in zip(v, w)]
        u[j] = [plus(scale(Q(-4, 5), mul(conj(p), a)), scale(Q(3, 5), b))
                for a, b in zip(v, w)]
    check("unitary", times(adj(u), u) == eye(n))
    return u


def blocks(heights):
    n = 2*len(heights)
    a = [[O]*n for _ in range(n)]
    for i, c in enumerate(heights):
        a[2*i][2*i+1] = (c, 0)
        a[2*i+1][2*i] = (-c, 0)
    return a


def word(a, f):
    # Assign the initial odd positions in order, then match the complement.
    n, k = len(a), len(f)
    if k > n or (n-k) % 2:
        return O

    @lru_cache(None)
    def rec(h, ids):
        if not ids:
            return E
        if h < k:
            s, u, step = ids, f[h], 1
        else:
            s, u, step = ids[1:], a[ids[0]], 0
        z = O
        for j, i in enumerate(s):
            if u[i] != O:
                val = mul(u[i], rec(h+step, s[:j]+s[j+1:]))
                z = plus(z, scale((-1)**j, val))
        return z

    return rec(0, tuple(range(n)))


def check_rows():
    unit = Q(3, 4)
    a = unit**2
    examples = [(0,), (Q(2, 5),), (0, 0), (0, Q(2, 3)), (Q(1, 4),)*2,
                (0, 0, 1), (0, Q(1, 2), Q(3, 4)), (Q(1, 8), Q(2, 3), 1),
                (Q(1, 9), Q(1, 9), Q(3, 4), 1)]
    for d in examples:
        n = 2*len(d)
        for _ in range(2):
            u, g = unitary(n), unitary(n, True)
            # A = conjugate(U) B U*, U^T A U = B. All rotations have det 1.
            a0 = times(times([list(map(conj, r)) for r in u], blocks(d)), adj(u))
            ag = times(times(g, a0), adj(g))
            check("skew", a0 == [row(-1, r) for r in zip(*a0)])
            pf = word(a0, [])
            check("vacuum", pf == (prod(d), 0))
            z = [(Q(rng.randint(-3, 3), 20), Q(rng.randint(-3, 3), 20)) for _ in range(n)]
            cap = Q(4, 5)
            first, last = row(unit, map(conj, z)), row(unit/cap, times([z], a0)[0])
            ans = scale(a/cap*length2(z), pf)
            check("ordered equation", word(a0, [first, last]) == ans)
            check("reverse sign", word(a0, [last, first]) == scale(-1, ans))
            check("calibration", all(length2(r) <= a for r in (first, last)))
            check("odd", word(a0, [first]) == O)
            check("overfull", word(a0, [first]*(n+2)) == O)
            prices = []
            for j in range(len(d)+1):
                opt = a**j * prod(d[j:])
                prices.append(opt)
                f = [row(unit, r) for r in adj(u)[:2*j]]
                check("fixed count equality", word(a0, f) == (opt, 0))
                check("gauge covariance", word(ag, times(f, adj(g))) == (opt, 0))
                if j:
                    phase = [[mul(I, z) for z in f[0]]] + f[1:]
                    check("first slot phase", word(a0, phase) == (0, opt))
                    e = [[(Q(rng.randint(-2, 2), 12), Q(rng.randint(-2, 2), 12))
                          for _ in range(n)] for _ in range(2*j)]
                    check("fixed count upper", max(map(length2, e)) <= a and
                          norm2(word(a0, e)) <= opt**2)
                    check("duplicate", word(a0, [e[1]]+e[1:]) == O)
                if any(h == 0 for h in d) and opt:
                    check("singular saturation", pf == O and word(a0, f) != O)
            check("hard maximum", max(prices) == prod(max(a, h) for h in d))
            for c in (Q(1, 8), Q(2, 3), Q(99, 100)):
                h = prod(max(a*c, v) for v in d)
                total = sum(x*c**j for j, x in enumerate(prices))
                check("shrunk hard", h <= total <= max(prices)/(1-c))


def check_search():
    def blend(v, w, c):
        return [plus(scale(c, x), scale(1-c, y)) for x, y in zip(v, w)]

    for h in (0, Q(1, 4), Q(2, 3), 1):
        for u in (Q(1, 5), Q(1, 3), Q(3, 4), 1):
            a = blocks((h, 1))
            # Candidates have one coordinate, hence exact lengths and strict merits.
            candidates = []
            for i, length in product((2, 0, 1), (Q(3, 2), Q(1, 2), 1, Q(3, 4), Q(3, 5))):
                x = row(length, eye(4)[i])
                if i % 2:
                    x = [mul(I, w) for w in x]
                merit = min(length-Q(1, 2), 1-length, u-length*(1 if i == 2 else h))
                candidates.append((x, merit))
            at, target = next(((i + ceil(Q(1)/e), x)
                               for i, (x, e) in enumerate(candidates) if e > 0), (0, [O]*4))
            for depth in sorted(set(range(24)) | {max(0, at-1), at, at+1, at+100}):
                y = [O]*4
                for i in reversed(range(min(depth, len(candidates)))):
                    x, e = candidates[i]
                    y = blend(x, y, max(0, min(1, (depth-i)*e)))
                check("search norm", length2(y) <= 1)
                check("search image", length2(times([y], a)[0]) <= u**2)
                if depth >= at:
                    check("search stable", y == target)

# Rigorous rational enclosures for roots and logarithms. Only positive arguments
# enter the logarithms. The tests marked "tiny" also allow a zero input height.
GRID = 2**96


def root(x, n):
    if x == 0:
        return Q(0), Q(0)
    z = x*GRID**n
    a, b = 0, 2**((z.numerator.bit_length()+n-1)//n)
    while a+1 < b:
        c = (a+b)//2
        if c**n*z.denominator <= z.numerator:
            a = c
        else:
            b = c
    lo, hi = Q(a, GRID), Q(b, GRID)
    check("root enclosure", lo**n <= x < hi**n)
    return lo, hi


def ln_small(x):
    # 1 <= x <= 2. Outward rounding before the atanh series caps denominator size.
    if not 1 <= x <= 2:
        raise ArithmeticError(x)
    z = (x-1)/(x+1)
    lo, hi = Q(int(z*GRID), GRID), Q(ceil(z*GRID), GRID)
    n = 32

    def partial(r):
        out = 0
        for j in reversed(range(n)):
            out = Q(2, 2*j+1)+r*r*out
        return r*out

    return partial(lo), partial(hi)+2*hi**(2*n+1)/((2*n+1)*(1-hi**2))


LOG2 = ln_small(Q(2))


@lru_cache(maxsize=768)
def log_interval(x):
    if x < 1:
        a, b = log_interval(1/x)
        return -b, -a
    if x <= Q(5, 4):
        # Resolve tiny positive differences without any absolute rounding floor.
        h = x-1
        lower = h-h*h/2
        return lower, lower+h**3/3
    k = max(0, x.numerator.bit_length()-x.denominator.bit_length())
    if 2**k > x:
        k -= 1
    lo, hi = ln_small(x/2**k)
    return lo+k*LOG2[0], hi+k*LOG2[1]


def lifted(d, m, t, p):
    # d is the list of squared native heights counted once per skew pair.
    return [(m*m+(1-m*m)*h)**p+t**(2*p) for h in d]


def pressure(d, m, t, p):
    return root(prod(lifted(d, m, t, p)), 2*p)


def check_factors():
    levels = (Q(0), Q(1, 10**8), Q(1, 17), Q(1, 2), Q(9, 10), Q(1))
    for h, p, t in product(levels, (1, 2, 3, 4, 19), levels[1:]):
        check("tiny factor", h**p+t**(2*p) <= (h+t*t)**p)
        for m in levels:
            v = m*m+(1-m*m)*h
            check("height", max(h, m*m) <= v <= min(m*m+h, 1))
            v2 = (m*m+t*t)/(1+t*t)
            check("shifted mass", (1+t*t)*(v2+(1-v2)*h) == v+t*t)
            b = v**p+t**(2*p)
            for s in (Q(0), t/3, t):
                if not (m or s):
                    continue
                a = v**p+s**(2*p)
                x = 1+t**(2*p)/(m**(2*p)+s**(2*p))
                check("scalar width", 1 <= b/a <= x)
                check("logarithmic bound",
                      log_interval(b/a)[1] <= (1+log_interval(x)[0])*(t**(2*p)/b))
                if s == t:
                    check("endpoint tie", a == b)


def check_mixtures():
    # Nonidentical weights, zero pairs, threshold ties, nontrivial skew multiplicity.
    configs = [(Q(1, 7), (0, 0, Q(1, 16), 1)), (Q(2, 5), (0, Q(1, 4), 1, 1)),
               (Q(3, 11), (Q(1, 64), Q(1, 64), Q(1, 4), 1)),
               (Q(1, 9), (Q(1, 16), Q(1, 4), Q(1, 4), Q(1, 2))),
               (Q(1, 2), (Q(1, 4), Q(1, 2), 1, 1))]
    for p, m, t in product((1, 2, 4, 9), (Q(0), Q(1, 100), Q(1, 8)), (Q(1, 2), Q(3, 4), Q(1))):
        zt_lo = zt_hi = mt_lo = 0
        for w, d in configs:
            lo, hi = pressure(d, m, t, p)
            zt_lo += w*lo
            zt_hi += w*hi
            mt_lo += w*lo*sum(2*t**(2*p)/v for v in lifted(d, m, t, p))
        for s in ((t/37, t/4) if not m else (Q(0), t/37, t/4)):
            zs_lo = sum(w*pressure(d, m, s, p)[0] for w, d in configs)
            cost = (1+log_interval(1+t**(2*p)/(m**(2*p)+s**(2*p)))[0])/(4*p)
            check("tilted count", log_interval(zt_hi/zs_lo)[1]*zt_hi <= cost*mt_lo)
        for b, k in product((Q(1, 8), Q(1, 4), Q(1, 2)), range(1, 5)):
            num = sum(w*pressure(d, m, 0, p)[1] for w, d in configs
                      if sum(h <= b*b for h in d) >= k)
            if num and 4*(m*m+b*b) <= t*t:
                check("rank pressure", 2**k*num <= zt_lo)
        if m == 0:
            d = (Q(1, 64), Q(1, 64), Q(1), Q(1))
            p0 = pressure(d, m, 0, p)
            check("unlifted paired vacuum", p0[0] <= Q(1, 64) < p0[1])
            check("zero-pair lift", pressure(configs[0][1], m, t, p)[0] > 0)


def check_degrees():
    from itertools import combinations
    from math import comb

    for p, m, t, v in product((1, 4, 9), (Q(0), Q(1, 29), Q(1, 8)),
                              (Q(1, 2), Q(1)), (Q(1, 8), Q(1, 4))):
        for zero in (0, 1, 2):
            d = sorted([Q(0)]*zero+[v*v/2]*(2-zero)+[v*v, Q(1)])
            slots = [h for h in d for _ in (1, 2)]
            keep = [h for h in slots if h <= v*v]
            heights = [(m*m+(1-m*m)*h)**p for h in slots]
            base = prod(heights)
            partial = base
            for j in range(1, len(slots)+1):
                coef = sum(prod(heights[a] for a in rest)
                           for rest in combinations(range(len(slots)), len(slots)-j))
                partial += t**(2*p*j)*coef
                if j <= len(keep):
                    lower = comb(len(keep), j)*(t*t/(2*v*v))**(p*j)*base
                    check("restricted degree", partial >= lower)
                    check("restricted coefficient", t**(2*p*j)*coef >= lower)
                if m == 0:
                    check("restricted zero slots", (partial > 0) == (j >= 2*zero))
            check("restricted to full", partial == prod(x+t**(2*p) for x in heights))


def check_reports():
    from pathlib import Path
    import runpy
    parse = runpy.run_path(str(Path(__file__).with_name("verify.py")))["parse"]
    name = "SoftRank.capture"
    ok = "'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
    inherited = "Try this: abel_nf\n"
    test = "SoftRank.Capture"
    check("valid wrapped report", parse(ok.replace(" Classical", "\n Classical"), [name], test)
          == {name: ["Classical.choice", "Quot.sound", "propext"]})
    for message in ("", ok+"\n"+ok, inherited+ok, ok+"\ntest output", "warning\n"+ok,
                    ok.replace("propext", "sorryAx"), ok.replace("choice", "fiction"),
                    ok.replace("propext", "Quot.sound"), ok.replace(name, name+"_unrelated"),
                    ok.replace("axioms:", "axiom:"), "  "+ok):
        try:
            parse(message, [name], test)
        except ValueError:
            check("reject altered report", True)
        else:
            raise AssertionError("accepted "+message)


def main():
    check_rows()
    check_search()
    check_factors()
    check_mixtures()
    check_degrees()
    check_reports()
    for name in sorted(checks):
        print(f"{name}: {checks[name]}")
    print(f"PASS {sum(checks.values())} checks in {len(checks)} groups")


if __name__ == "__main__":
    main()
