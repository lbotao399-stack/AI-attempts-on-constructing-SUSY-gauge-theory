"""Finite lift, inherited-word and raw packing tests.

The centered parent, binary flux, spin transitions and diameter rules
are those of Odd/charts and Winding/comparison. Use local patch data,
not a globally flat field. In one real color use two sites a,b and a
spin pair. In each spin copy P0 fills a, P1 fills (3a+4s b)/5, where s
is the spin transition. This finite CAR model tests A/regions (1) and
the ordering in its section 2. Its compression is the identity on the
one-particle space, so the internal contraction M is P0. The rational
projections and exceptional coefficients are fixtures, not estimates
or fitted values of the Wilson step.

For the packing test T,U are disjoint, commuting particle-hole pairs,
T^2=U^2=0. Distinguish the unforced logarithm from the forced sum with
exact assignments. Include an entry of weight zero at the base input,
retaining its label at every evaluation as in Additive/reset section 5.
"""

import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


L = 3
N0 = 32*3**4
N = 3*N0
FINE = L*N
ROOT = (-2,)*4
PLANES = tuple(combinations(range(4), 2))


def step(x, axis, distance=1):
    return tuple(v+distance*(i == axis) for i, v in enumerate(x))


def sheet(x, n):
    return tuple((v+(n//N0-1)//2)//n for v in x)


def parent(x):
    return tuple((v+L//2)//L for v in x)


def spin(x, y, n):
    return (-1)**((sum(sheet(y, n))-sum(sheet(x, n))) % 2)


def pairing(bits, x, y):
    return (-1)**(sum(c*x[i]*y[j] for c, (i, j) in zip(bits, PLANES, strict=True)) % 2)


def center(bits, x, y, n):
    u, v = sheet(x, n), sheet(y, n)
    return pairing(bits, u, tuple(b-a for a, b in zip(u, v, strict=True)))


def geometry():
    classes = checks = 0
    for bits in product((0, 1), repeat=6):
        if (bits[0]*bits[5]+bits[1]*bits[4]+bits[2]*bits[3]) % 2 != 1:
            continue
        classes += 1
        for value, (i, j) in zip(bits, PLANES, strict=True):
            a = ROOT
            face = (a, step(a, i), step(step(a, i), j), step(a, j), a)
            edges = tuple(zip(face[:-1], face[1:], strict=True))
            assert prod(center(bits, x, y, N) for x, y in edges) == (-1)**value
            assert all(spin(x, y, N) == -1 for x, y in edges)
            for deck in product((0, 1), repeat=4):
                def move(x):
                    return tuple(v+N*k for v, k in zip(x, deck, strict=True))
                for x, y in edges:
                    sx, sy = move(x), move(y)
                    hx = pairing(bits, deck, sheet(x, N))
                    hy = pairing(bits, deck, sheet(y, N))
                    assert center(bits, sx, sy, N) == hx*center(bits, x, y, N)*hy
                    segment = [tuple(L*v+k*(w-v) for v, w in zip(sx, sy, strict=True))
                               for k in range(L+1)]
                    for r, t in zip(segment[:-1], segment[1:], strict=True):
                        assert sheet(r, FINE) == sheet(parent(r), N)
                        assert center(bits, r, t, FINE) == center(bits, parent(r), parent(t), N)
                        assert spin(r, t, FINE) == spin(parent(r), parent(t), N)
                    checks += 1
    assert classes == 28
    return checks


# Ordered Fock action supplies a calculation independent of Wick pairing.
def act(state, creates, column):
    out = {}
    for occupied, coeff in state.items():
        for i, v in enumerate(column):
            bit = 1 << i
            if not v or bool(occupied & bit) == creates:
                continue
            key = occupied ^ bit
            sign = (-1)**((occupied & (bit-1)).bit_count())
            out[key] = out.get(key, 0)+sign*coeff*v
    return {k: v for k, v in out.items() if v}


def words(s):
    # Mode order a,b,a',b'. The primed modes give the identical spin copy.
    a, b, ap, bp = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    ca, da, cb = (True, a), (False, a), (True, b)
    cap, dap, cbp = (True, ap), (False, ap), (True, bp)
    ra, rb = Q(3, 5), s*Q(4, 5)
    u = (ra, rb, 0, 0)
    up = (0, 0, ra, rb)
    x = (1-ra*ra, -ra*rb, 0, 0)  # (1-P1)e_a
    y = (ra*rb, rb*rb, 0, 0)     # P1 e_b
    incoming = ((True, x), (False, y))
    number = (ca, da)
    move = (da, cb)
    vacuum = {5: Q(1)}

    def evaluate(word, start):
        for create, col in reversed(word):
            start = act(start, create, col)
        return start

    # In each spin copy Q=ra C_a D_a - rb D_a C_b maps a to u.
    transfer = {}
    for (c, left), (d, right) in product(((ra, number), (-rb, move)),
                                         ((ra, (cap, dap)), (-rb, (dap, cbp)))):
        for k, v in evaluate(left+right, vacuum).items():
            transfer[k] = transfer.get(k, 0)+c*d*v
    assert transfer == evaluate(((True, u), (True, up)), {0: 1})
    exact = s*evaluate(incoming, transfer)[5]

    # Comparison C_a D_a contributes its half CAR and antisymmetric
    # contraction separately. The second suffix has only (13)(24).
    ordinary = x[0]*y[0]
    half = Q(1, 2)
    diag = ordinary*half+ordinary*(1-half)
    cross = -x[0]*y[1]
    assert evaluate(incoming+number, vacuum)[5] == diag
    assert evaluate(incoming+move, vacuum)[5] == cross
    assert evaluate(incoming+move+number, vacuum)[5] == cross
    assert cross == Q(-256, 625)
    assert exact == s*ra*(ra*diag-rb*cross) == Q(192, 625)
    assert s*ra*(ra*diag+rb*cross) != exact  # erased crossing sign
    assert s*ra*(ra*diag*half-rb*cross) != exact  # lost CAR scalar
    assert s*ra*(-rb*cross) != exact  # erasing the same creation key across lists
    return exact, cross


def history():
    # A rightmost number operator contracts away in move+number. Its
    # closed path and a separate negative hybrid query still count.
    source = tuple(L*v for v in ROOT)
    target = step(source, 0, L)
    s = spin(source, target, FINE)
    lifted, crossed = words(1)
    physical, _ = words(s)
    assert s == -1 and physical == lifted and s*physical != lifted
    assert spin(ROOT, parent(target), N) == s
    assert spin(source, step(source, 0, FINE), FINE) == -1
    # A path along one axis fills an interval of sites, including both
    # endpoints. An interval reaching a half period has maximal diameter.
    def route(length):
        sites = [step(source, 0, k) for k in range(length+1)]
        old = min(sites[-1][0]-sites[0][0], FINE//2)
        parents = {parent(x)[0] for x in sites}
        assert len(parents) == max(parents)-min(parents)+1
        new = min(max(parents)-min(parents), N//2)
        ap = prod(spin(x, y, FINE) for x, y in zip(sites, sites[1:]))
        return old, new, ap

    short = route(L)
    boundary = route(FINE//32)
    winding = route(FINE)
    assert short == (L, 1, s)
    assert boundary[0] < FINE//16 and boundary[1] == N//32
    assert winding == (FINE//2, N//2, -1)
    b = 3
    m = N//(96*b)
    for _, d, _ in (boundary, winding):
        assert (d+2*b)//(2*b+1) >= m
    # Label values include the occupied path even after both letters go.
    # In a second term only a negative hybrid consultation reaches the cut.
    entries = (("local", short, physical),
               ("negative", boundary, crossed/7),
               ("occupied", winding, winding[2]*crossed/11))
    def keep(record):
        return record[0] < FINE//16 and record[1] < N//32
    correct = sum(c for _, h, c in entries if keep(h))
    assert correct == lifted
    assert boundary[0] == FINE//32
    for _, h, _ in entries:
        assert keep(h) == (h[0] < FINE//32 and h[1] < N//32)
    for name in ("negative", "occupied"):
        erased = sum(c for k, h, c in entries if keep(short if k == name else h))
        assert erased != correct
    return physical, m


# Coefficients of 1,T,U,TU in that order. The two pairs commute.
def add(*xs):
    return tuple(map(sum, zip(*xs, strict=True)))


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return a*e, a*f+b*e, a*g+c*e, a*h+b*g+c*f+d*e


def flags(x):
    # Every face incident to one changed positive edge on a locally
    # identity patch fails. Use all four vertices of all six faces.
    return frozenset(step(v, axis, d) for v in (x, step(x, 0))
                     for axis in (1, 2, 3) for d in (-1, 0, 1))


def packing(r):
    x, y = step(ROOT, 0, 8), step(ROOT, 0, 24)
    a, b = flags(x), flags(y)
    assert len(a) == len(b) == 14 and not a & b
    bad = a | b
    bridge = frozenset(step(ROOT, 0, j) for j in range(9, 25))
    old = frozenset((ROOT, step(ROOT, 0)))
    enlarged = old | frozenset(step(ROOT, 0, j) for j in range(26))
    assert not old & bad and enlarged & a and enlarged & b
    st, su = spin(x, step(x, 1), N), spin(ROOT, step(ROOT, 0), N)
    assert st == su == -1
    unit = (1, 0, 0, 0)

    def trial(delta, t_sign, u_sign):
        # Independent signed pullback of the two exterior pairs.
        def pullback(poly):
            c0, ct, cu, ctu = poly
            return c0, t_sign*ct, u_sign*cu, t_sign*u_sign*ctu

        attach = (0, 0, u_sign*r, 0)  # (chi_old-chi_enlarged) r U
        # One fixed list, including a zero-weight bridge at delta=0.
        records = (
            ("a", a | {step(x, 0, 2)}, a, (Q(2, 3)+delta, Q(t_sign, 5), 0, 0)),
            ("b", b, b, (Q(5, 7)-delta, 0, 0, 0)),
            ("b_query", b | (bridge-bad), b, (Q(1, 3), 0, 0, 0)),
            ("ab", bad | bridge, bad, (Q(-10, 21), 0, 0, 0)),
            ("added", bad | bridge, bad, (delta, 0, 0, 0)),
        )
        assert all(support & bad == assigned for _, support, assigned, _ in records)

        def enumerate_terms(forget=False):
            for chosen in product((0, 1), repeat=len(records)):
                used = covered = frozenset()
                value, keys = unit, ()
                for take, (name, support, assigned, c) in zip(chosen, records, strict=True):
                    if not take:
                        continue
                    if forget and name == "b_query":
                        support = b
                    if used & support:
                        break
                    used |= support
                    covered |= assigned
                    keys += (name,)
                    value = mul(value, c)
                else:
                    if covered == bad:
                        yield keys, value

        terms = dict(enumerate_terms())
        assert set(terms) == {("a", "b"), ("ab",), ("added",)}
        raw = add(*terms.values())
        assert raw != add(*(v for _, v in enumerate_terms(True)))
        # The enlarged mask is zero. Its missing term merges both
        # owners, so it contributes once per packing, never per flag.
        forced = add(raw, *(mul(value, attach) for value in terms.values()))
        assert forced == mul(add(unit, attach), raw)
        assert forced != raw and forced != mul(add(unit, attach, attach), raw)
        return {k: pullback(p) for k, p in terms.items()}, pullback(raw), pullback(forced)

    def matched(delta):
        lifted = trial(delta, 1, 1)
        physical = trial(delta, st, su)
        assert lifted == physical
        return physical[1:]

    raw, forced = matched(Q(0))
    assert raw == (0, Q(1, 7), 0, 0) and forced[3] == r/7
    # With zero scalar body no log of this packing exists. The raw
    # finite difference at the fixed labels remains a polynomial.
    delta = Q(1, 13)
    new, changed = matched(delta)
    diff = (Q(22, 21)*delta-delta**2, -delta/5, 0, 0)
    assert new == add(raw, diff)
    assert changed == add(forced, mul((1, 0, r, 0), diff))
    assert matched(-delta)[0][0]+new[0] == -2*delta**2
    return forced[3]


if __name__ == "__main__":
    count = geometry()
    value, reserve = history()
    merged = packing(value)
    obj = {"assigned_sites": 28, "attached_TU": str(merged), "classes": 28,
           "edge_checks": count, "inherited": str(value), "m": reserve,
           "scope": "local geometry and rational CAR fixture"}
    print(json.dumps(obj,sort_keys=True,separators=(',',':')))
