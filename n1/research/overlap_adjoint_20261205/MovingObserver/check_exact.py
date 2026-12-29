#!/usr/bin/env python3
"""Exact finite tests of the moving observer, independent of Lean."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations, product
from math import isqrt, prod
from pathlib import Path
from random import Random
import runpy

HERE = Path(__file__).resolve().parent
for donor, expected in (
        ("ObserverRank", "3d30a360a2139d2612c804dc758e67729e07abf75b759f7a021cc7b9d4c1baba"),
        ("PositiveHistory", "08c815b6aa65c7d1da4dd193dfb7754f494a9b4653e0c574979a6ec0b84a0586")):
    if sha256((HERE.parent / donor / "check_exact.py").read_bytes()).hexdigest() != expected:
        raise ValueError("Changed algebra library " + donor)
LIB = runpy.run_path(str(HERE.parent / "ObserverRank/check_exact.py"))
G, partner, tr, mm, mv, dot, diag, combine, frame = (
    LIB[k] for k in "Gauss partner tr mm mv dot diag combine frame".split())
plans = LIB["PREVIOUS"]["plans"]
rng = Random(3051703)
checks = Counter()


def check(label, ok):
    if not ok:
        raise AssertionError(label)
    checks[label] += 1


def scale(a, x):
    return tuple(tuple(a*v for v in row) for row in x)


def rep(values):
    return tuple(z for z in values for _ in range(4))


def kron4(a):
    return tuple(tuple(x if i == j else Q(0) for x in row for j in range(4))
                 for row in a for i in range(4))


def ceiling(q):
    """Smallest integer multiple of 2^-48 whose square is at least q."""
    p = 2**48
    k = isqrt(q.numerator*p*p // q.denominator)
    r = Q(k + (k*k*q.denominator != q.numerator*p*p), p)
    if not (q <= r*r and (not r or (r-1/Q(p))**2 < q)):
        raise ArithmeticError("squared norm")
    return r


def norm_sq(v):
    return sum(x.sq() for x in v)


def difference(v, w):
    return tuple(x-y for x, y in zip(v, w, strict=True))


DATA = ((Q(0), Q(1)), (Q(5, 13), Q(12, 13)), (Q(5, 13), Q(12, 13)),
        (Q(3, 5), Q(4, 5)), (Q(4, 5), Q(3, 5)), (Q(1), Q(0)))
H = Q(5, 13)
CUT = H*H
IDENTITY = diag([Q(1)]*24)


def spectral(e, f):
    a = scale(0, IDENTITY)
    for c, proj in e.items():
        a = combine(1, a, f(c), proj)
    return a


def observation(e, shift):
    # Mix three pairs of distinct heights in the native real quaternionic frame.
    ratio = ((Q(4, 5), Q(3, 5)), (Q(12, 13), Q(5, 13)), (Q(24, 25), Q(7, 25)))
    ratio = ratio[shift:] + ratio[:shift]
    r, s = tr(ratio)
    eps = max(x*x for x in s)
    t = range(1, 7)
    o = tuple(tuple(int(i == j)-Q(2*i*j, sum(k*k for k in t)) for j in t) for i in t)
    plus = tuple(tuple(u*x+v*y for x, y in zip(o[i], o[i+3], strict=True))
                 for i, (u, v) in enumerate(ratio))
    minus = tuple(tuple(-v*x+u*y for x, y in zip(o[i], o[i+3], strict=True))
                  for i, (u, v) in enumerate(ratio))
    j, w = kron4(plus), kron4(minus)
    ident = diag([Q(1)]*12)
    u = scale(Q(3, 5), ident) + scale(Q(4, 5), ident)
    # Three unequal positive energies and a twelve-dimensional output nullspace.
    sigma = Q(7, 9)
    singular = rep(sigma*x for x in (1, Q(12, 13), Q(24, 25)))
    b = mm(u, mm(diag(singular), j))
    q = mm(u, j)
    gram = mm(b, tr(b))
    root = mm(u, mm(diag(singular), tr(u)))
    inverse = mm(u, mm(diag([1/x for x in singular]), tr(u)))
    check("singular Gram", mm(root, root) == gram and mm(inverse, b) == q)
    check("singular Gram", mm(root, q) == b and mm(gram, inverse) == root)
    check("singular Gram", mm(root, inverse) == mm(q, tr(q)) != IDENTITY)
    p = mm(tr(q), q)
    null = mm(tr(w), w)
    check("full polar", mm(tr(j), j) == p == combine(1, IDENTITY, -1, null))
    check("full polar", mm(q, p) == q and mm(b, null) == scale(0, b))
    low = spectral(e, lambda c: int(c <= H))
    energy = spectral(e, lambda c: c*c)
    check("original cut", sum(low[i][i] for i in range(24)) == 12)
    check("original cut", mm(low, p) != mm(p, low))
    check("whole low and kernel", mm(mm(j, low), tr(j)) == diag(rep(x*x for x in r)))
    check("whole low and kernel", mm(mm(w, low), tr(w)) == diag(rep(x*x for x in s)))
    high_floor = tuple(v*v*DATA[i][0]**2 + r[i]**2*DATA[i+3][0]**2 for i, v in enumerate(s))
    check("whole low and kernel", mm(mm(w, energy), tr(w)) == diag(rep(high_floor)))
    check("whole low and kernel", min(high_floor) >= (1-eps)*CUT and eps <= Q(1, 2))

    def factor(c):
        return c*c/(c*c+CUT)

    a = spectral(e, factor)
    compressed = tuple(v*v*factor(DATA[i][0])+r[i]**2*factor(DATA[i+3][0])
                       for i, v in enumerate(s))
    check("compressed inverse", mm(mm(w, a), tr(w)) == diag(rep(compressed)))
    check("compressed inverse", min(compressed) >= (1-eps)/2 >= Q(1, 4))
    z = mm(tr(w), mm(diag(rep(1/c for c in compressed)), w))
    check("compressed inverse", mm(mm(z, a), null) == null == mm(null, mm(a, z)))
    # F acts on columns, T on rows. Singular energy c=0 is included.
    f = combine(1, IDENTITY, -1, mm(a, z))
    check("reading", mm(p, f) == f and mm(f, p) == p and mm(f, f) == f)
    check("reading", mm(e[0], f) == e[0] and f != p and f != tr(f))
    check("reading", mm(f, e[0]) != e[0])
    check("reading", mm(f, tr(b)) == tr(b))
    check("closed graph", mm(b, z) == scale(0, b))
    omitted = combine(1, IDENTITY, -1, f)
    check("closed graph", mm(energy, combine(1, z, -1, omitted)) == scale(CUT, omitted))
    fallback_z = scale(1+CUT, null)
    check("closed graph", combine(1, fallback_z, -1, null) == scale(CUT, null))
    # Earlier coefficients and the compressed output of any input column.
    for reading in (p, f):
        lifted = mm(q, reading)
        check("output", mm(tr(q), lifted) == reading)
        check("output", mm(tr(lifted), lifted) == mm(tr(reading), reading))
        earlier = mm(tuple(tuple(rng.randint(-1, 1) for _ in range(24)) for _ in range(3)), b)
        check("output", mm(earlier, tr(reading)) == earlier)
    return q, f, p

def test_lines(e, ci, raw, inv, k, m, q, f, fallback, rows):
    changed = tuple(mv(f, x) for x in rows)
    radii = tuple(ceiling(norm_sq(x)) for x in rows)
    n = len(rows)
    price = 1/m if fallback else 2/H
    for i, (x, y) in enumerate(zip(rows, changed, strict=True)):
        rate = norm_sq(x)*price*price
        check("massive omission", norm_sq(mv(tr(inv), difference(x, y))) <= rate)
        check("centered omission", norm_sq(mv(tr(k), difference(x, y))) <= rate)
        check("norm", norm_sq(y) <= 25*norm_sq(x))
        check("paired", mv(f, partner(x)) == partner(y))
        check("paired", mv(q, partner(y)) == partner(mv(q, y)))
        check("lift", mv(tr(q), mv(q, y)) == y and norm_sq(mv(q, y)) == norm_sq(y))
        check("lift", radii[i]**2 >= norm_sq(x))
    for c in e:
        check("trace", int(c <= H) <= 4*CUT*(1-c*c)/(c*c+m*m*(1-c*c)))
        check("smooth price", c*c*4*CUT <= (c*c+CUT)**2)
    kernels = (raw, ci, scale(1-m, mm(k, ci)))
    bins = {}
    for h, proj in e.items():
        mats = tuple(mm(proj, a) for a in kernels)
        check("unit identity", combine(1, mats[1], 1, mats[2]) == mats[0])
        for a in mats:
            check("skew", tr(a) == scale(-1, a))
        # Different cuts generally do not remain orthogonal after compression.
        qproj = mm(q, mm(proj, tr(q)))
        if h == 0:
            check("noncommuting compression", mm(qproj, qproj) != qproj)
        for status, vectors in enumerate((rows, changed)):
            right = tuple(tuple(mv(a, y) for y in vectors) for a in mats)
            for i, x in enumerate(vectors):
                for j in range(n):
                    both, unit, centered = (dot(x, col[j]) for col in right)
                    check("same-height split", both == unit+centered)
                    bins[status, i, j, h] = (G(0), unit, centered, both)
        # An independent evaluation through Q E_c (D_m)^(-1) C^(-1) Q^T.
        for index, a in enumerate(mats):
            out = mm(q, mm(a, tr(q)))
            for i in range(0, n, 2):
                value = dot(mv(q, changed[i]), mv(out, mv(q, changed[i+1])))
                check("ordered compressed reading",
                      value == bins[1, i, i+1, h][(3, 1, 2)[index]])
    for i, j in product(range(n), repeat=2):
        # The flag is allowed to vary independently at each whole height.
        def maximum(h):
            return max(ceiling((v-u).sq()) for v, u in zip(
                bins[0, i, j, h], bins[1, i, j, h], strict=True))
        check("joint line", sum(maximum(h) for h in e) <= 6*radii[i]*radii[j]*price)
        for status in (0, 1):
            def cost(h):
                return max(ceiling(v.sq()) for v in bins[status, i, j, h])
            cap = radii[i]*radii[j]*(25 if status else 1)
            check("absolute price", sum(cost(h) for h in e) <= cap/m)
            check("high tail", sum(cost(h) for h in e if h > H) <= cap/H)
    return bins, max(radii), price


def cells(bins, e, m, radius, price):
    heights = sorted(e)
    for d in range(4):
        assignments = defaultdict(list)
        totals = defaultdict(lambda: G(0))
        for p, (sign, pairs) in enumerate(plans(tuple(range(2*d)))):
            for labels in product(range(len(heights)), repeat=d):
                # The label depends on this matching and on the actual heights.
                # Keep exact coincidences across different matchings.
                selected = tuple(heights[j] for j in labels)
                label = ((sum(labels)+p) % 3, sum(selected) % Q(1, 2))
                flag = tuple((j+2*i+v+3*u+p) % 4 for i, ((v, u), j) in
                             enumerate(zip(pairs, labels, strict=True)))
                weight = G(Q(3, 5)*sign, Q(4, 5)*(-1)**(p+sum(labels)))
                terms = [prod((bins[s, v, u, h][b] for (v, u), h, b in
                               zip(pairs, selected, flag, strict=True)), start=G(1))
                         for s in (0, 1)]
                values = tuple(weight*term for term in terms)
                totals[label] += values[0]-values[1]
                assignments[label].append(values)
        # A dummy output cell can be appended without altering the variation.
        totals["empty"] = G(0)
        l1 = sum(ceiling(a.sq()) for a in totals.values())
        check("diagonal fiber", all(sum(v for v, _ in pairs)-sum(u for _, u in pairs)
                                    == totals[b] for b, pairs in assignments.items()))
        check("diagonal fiber", l1 == sum(len(pairs)*Q(ceiling(totals[b].sq()), len(pairs))
                                         for b, pairs in assignments.items()))
        count = prod(2*i+1 for i in range(d))
        check("matching count", sum(map(len, assignments.values())) == count*len(e)**d)
        check("joint envelope", l1 <= count*(5*radius)*(25*radius**2/m)**max(0, d-1) *
              (2*d*radius)*price)
        if d == 0:
            check("empty word", l1 == 0)
        if d == 3:
            check("coupled cells", len(assignments) > 1 and l1 > 0)


def matrices():
    for shift, m in enumerate((Q(1, 37), Q(2, 11), H)):
        _, e, ci, raw, inv, k = frame(DATA, m)
        q, f, p = observation(e, shift)
        rows = tuple(tuple(G(rng.randrange(-3, 4), rng.randrange(-3, 4))
                           for _ in range(24)) for _ in range(6))
        for fallback, reading in enumerate((f, p)):
            bins, r, price = test_lines(e, ci, raw, inv, k, m, q, reading, fallback, rows)
            cells(bins, e, m, r, price)

def step_weights():
    # L=3, J=6. At both steps the probability stencil uses J-1 boxes.
    w = Counter(map(sum, product((-1, 0, 1), repeat=5)))
    two = Counter()
    for i, j in product(w, repeat=2):
        two[3*i+j] += w[i]*w[j]
    return w, two


def seam(t, n):
    return -1 if (t//n) % 2 else 1


def axis(weights, b, roots):
    n = b*roots
    total = sum(weights.values())
    positive = [[0]*n for _ in range(roots)]
    signed = [[0]*n for _ in range(roots)]
    for i, d in product(range(roots), weights):
        x = b*i+d
        positive[i][x % n] += weights[d]
        signed[i][x % n] += seam(x, n)*weights[d]
    check("row occupancy", all(sum(row) == total for row in positive))
    check("column occupancy", all(sum(col)*b == total for col in tr(positive)))
    return positive, signed


def paths():
    w, two = step_weights()
    first, first_ap = axis(w, 3, 2)
    next_step, next_ap = axis(w, 3, 6)
    whole, whole_ap = axis(two, 9, 2)
    check("seam composition", mm(first_ap, next_ap) == tuple(map(tuple, whole_ap)))
    check("path composition", mm(first, next_step) == tuple(map(tuple, whole)))
    check("path composition", whole != whole_ap)
    b, n = 3, 6
    roots = tuple(product(range(2), repeat=4))
    sites = tuple(product(range(n), repeat=4))
    v = {x: rng.randrange(-7, 8) for x in sites}
    mass = sum(w.values())**4
    variance = 0
    means = {}
    for i in roots:
        weight = lambda x, mat: prod(mat[j][k] for j, k in zip(i, x, strict=True))
        m = sum(weight(x, first_ap)*v[x] for x in sites)
        square = sum(weight(x, first)*v[x]**2 for x in sites)
        means[i] = Q(m, mass)
        var = Q(square, mass)-means[i]**2
        check("path variance", var >= 0)
        variance += var
        if i == roots[0]:
            independent = 0
            for d in product(w, repeat=4):
                x = tuple(k % n for k in d)
                sign = prod(seam(k, n) for k in d)
                independent += prod(w[k] for k in d)*(sign*v[x]*mass-m)**2
            check("four-axis AP", Q(independent, mass**3) == var)
    for x in sites:
        col = sum(prod(first[j][k] for j, k in zip(i, x, strict=True)) for i in roots)
        check("full column", b**4*col == mass)
    check("norm deficit", b**4*variance == sum(y*y for y in v.values()) -
          b**4*sum(y*y for y in means.values()))
    for i in range(4):
        for shift in (-2*n, -n, n, 2*n):
            d = tuple(shift*int(j == i) for j in range(4))
            check("AP winding", prod(seam(k, n) for k in d) == (-1 if abs(shift) == n else 1))
    for start in ((0, 0, 0, 0), (3, 3, 3, 3), (0, 3, 0, 3)):
        for d in ((-5, 3, 4, -1), (1, -2, 3, -4), (5, 5, -5, -5)):
            for order in permutations(range(4)):
                y, sign = list(start), 1
                for j in order:
                    for _ in range(abs(d[j])):
                        z = y[j]+(1 if d[j] > 0 else -1)
                        sign *= seam(z, n)
                        y[j] = z % n
                end = tuple(x+t for x, t in zip(start, d, strict=True))
                check("AP transport order", sign == prod(seam(x, n) for x in end)
                      and tuple(y) == tuple(x % n for x in end))


def scalar_tests():
    check("strong threshold", Q(168, 25) < Q(27, 4))
    check("slope margin", Q(99, 100)*3/Q(22, 7)**2*Q(168, 25) > 2+Q(1, 64))
    check("hit margin", 1-Q(1, 256) >= Q(99, 100)+Q(1, 200))
    h = Q(511, 512)
    trace = -4+2*h+2+Q(1, 64)
    check("mass gains", trace == Q(3, 256) and trace-Q(1, 256) == Q(1, 128))
    check("mass gains", 1-h == Q(1, 512) and 2*h-2 == -Q(1, 256))
    for a in (Q(1, 37), Q(1, 5), Q(1, 2), Q(1)):
        chi = a/64
        gamma = chi/32
        check("moving depth", 8*gamma-chi == -3*chi/4 < -chi/2)
        check("sparse sites", 2*chi+4*gamma-a/8 == -6*chi+4*gamma)
        check("deficit", max(2*gamma-chi, 4*gamma-chi, -6*chi+6*gamma)
              == -7*chi/8 < -16*gamma)
    for L, P, m in product((3, 9, 81), (1, 7), (Q(1, 23), Q(1, 101))):
        w = 2*L*P*m
        total = 0
        for j in range(16):
            total += w
            check("tilted recurrence", 0 < w*L**j <= 2*L*P*m and total <= 4*L*P*m)
            w = w/(2*L**2)+P*m/L**j


if __name__ == "__main__":
    scalar_tests()
    paths()
    matrices()
    for group, count in sorted(checks.items()):
        print(f"{count:5d}  {group}")
    print(f"PASS {sum(checks.values())} exact finite tests in {len(checks)} groups.")
