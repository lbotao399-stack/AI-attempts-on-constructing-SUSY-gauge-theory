#!/usr/bin/env python3
"""Exact, standard-library replay for UV.md. Run python3 -I -B uv_checks.py.

The path test keeps cyclic path traces as independent formal symbols. The
N=4 AP test uses the actual free spectrum with its adjoint spin multiplicity.
The remaining lists test coefficient algebra, with no claim of realizability.
No numerical polar decomposition and no gauge quadrature are used.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb, prod


# Group-algebra keys are (ordered word in oriented shifts, Clifford bit mask).
# Expand ordered products before taking the site-color trace. Gamma matrices
# are Hermitian with squares +1. All nonidentity Clifford words are traceless.
def reduce_path(path):
    stack = []
    for a in path:
        if stack and stack[-1] == -a:
            stack.pop()
        else:
            stack.append(a)
    return tuple(stack)


def merge(*terms):
    result = Counter()
    for term in terms:
        result.update(term)
    return {k: v for k, v in result.items() if v}


def scale(x, p):
    return {k: v * x for k, v in p.items() if v * x}


def adj(p):
    return {(tuple(-i for i in reversed(w)), m):
            v * (-1)**comb(m.bit_count(), 2) for (w, m), v in p.items()}


def mul(p, q):
    result = Counter()
    for (w, m), c in p.items():
        for (t, l), d in q.items():
            inversions = sum((l & ((1 << i) - 1)).bit_count()
                             for i in range(4) if m & (1 << i))
            result[reduce_path(w + t), m ^ l] += c * d * (-1)**inversions
    return {k: v for k, v in result.items() if v}


def comm(p, q):
    return merge(mul(p, q), scale(-1, mul(q, p)))


def gram(p):
    return mul(adj(p), p)


def trace(p, side):
    # Normalized trace, so that the empty path means 1. Do not identify
    # oppositely oriented loops, and do not drop nontrivial winding paths.
    result = Counter()
    for (w, mask), c in p.items():
        if mask or any((w.count(i) - w.count(-i)) % side for i in range(1, 5)):
            continue
        while w and w[0] == -w[-1]:
            w = w[1:-1]
        loop = min((w[i:] + w[:i] for i in range(len(w))), default=())
        result[loop] += c
    return {k: v for k, v in result.items() if v}


def stencil():
    one = {((), 0): 1}
    t = [{((i+1,), 0): 1} for i in range(4)]
    g = [{((), 1 << i): 1} for i in range(4)]
    x = [scale(F(1, 2), merge(p, adj(p))) for p in t]
    y = [scale(F(1, 2), merge(p, scale(-1, adj(p)))) for p in t]
    ell = merge(scale(3, one), scale(-1, merge(*x)))
    k = merge(*(mul(g[i], y[i]) for i in range(4)))
    a = merge(ell, k)
    j = merge(a, scale(-1, adj(a)))
    p = merge(*(gram(v) for v in y))
    r = merge(gram(k), scale(-1, p))
    c = comm(ell, k)
    assert j == scale(2, k)
    assert gram(a) == merge(gram(ell), p, r, c)
    assert merge(gram(adj(a)), scale(-1, gram(a))) == scale(-2, c)
    assert adj(r) == r and adj(c) == c

    # Check both displacement/Clifford orthogonality counts using all
    # oriented plaquette commutators, including their order for [L,K].
    def plaquettes(ordered):
        return merge(*(scale(F(1, 16), gram(comm(u, v)))
                       for i in range(4) for b in range(4)
                       if i != b and (ordered or i < b)
                       for u in (t[i], adj(t[i])) for v in (t[b], adj(t[b]))))

    pc, pr = plaquettes(True), plaquettes(False)
    mixed = mul(gram(j), gram(a))
    for side in (4, 6, 8):
        assert trace(gram(j), side) == {(): 8}
        assert trace(p, side) == {(): 2}
        assert trace(gram(c), side) == trace(pc, side)
        assert trace(gram(r), side) == trace(pr, side)
        assert trace(mixed, side) == trace(merge(scale(104, one),
                                                  scale(4, gram(r))), side)
        assert len(trace(mixed, side)) == 13  # constant + 12 oriented plaquettes
    # A two-step path can close on the side-two torus.
    assert trace(gram(j), 2) != {(): 8}
    print("formal traces N=4,6,8: 8, mixed identity with 12 plaquette words,"
          " both commutator sums; N=2 exclusion checked")


def free_ap():
    # Four AP axes on the free N=4 background. At momentum k the scalar
    # Wilson part is 3-t*sqrt(2)/2, t=sum of the four cosine signs.
    # Then s(1-s)=1/(2*(L^2+2))=1/(u+v*sqrt(2)). Pair opposite signs.
    counts = Counter(sum(1 if k in (0, 3) else -1 for k in ks)
                     for ks in product(range(4), repeat=4))
    mean = F(0)
    hard = 0
    for t in (0, 2, 4):
        assert counts[t] == counts[-t]
        u, v = 22 + t*t, -6*t
        mean += F(counts[t] * u * (2 if t else 1), u*u - 2*v*v)
        # s >= 1/2 here, hence in band iff s(1-s) >= 63/4096.
        for sign in ((1, -1) if t else (1,)):
            a, b = 4096 - 63*u, -63*sign*v
            assert a > 0  # a+b sqrt(2) >= 0 iff b>=0 or a^2>=2b^2
            if b >= 0 or a*a >= 2*b*b:
                hard += counts[t]
    mean /= 4**4
    assert mean > F(1, 27)
    assert hard == 240 and 3*hard > 4**4 // 4
    print(f"free AP N=4: mean s(1-s)={mean}, hard quartets={3*hard}/768")


def coeffs(s):
    # Direct polynomial multiplication at x=m^2.
    out = [F(1)]
    for v in s:
        new = [F(0)] * (len(out) + 1)
        for j, a in enumerate(out):
            new[j] += v*a
            new[j+1] += (1-v)*a
        out = new
    return out


def lists():
    alphabet = [F(i, 128) for i in (0, 1, 2, 64, 126, 127, 128)]
    count = 0
    for s in combinations_with_replacement(alphabet, 5):
        a = coeffs(s)
        assert sum(a) == 1 and min(a) >= 0
        total = sum(v*(1-v) for v in s)
        band = [v for v in s if F(1, 64) <= v <= F(63, 64)]
        outside = [v for v in s if v not in band]
        marked = [prod(outside)*b for b in coeffs(band)] + [0]
        band_weight = sum(v*(1-v) for v in band)
        for j, b in enumerate(marked[:-1]):
            assert b <= a[j] and b <= a[0]*comb(len(s), j)*63**j
            assert (j+1)*marked[j+1] >= (band_weight-F(j, 4))*b
        for h in (0, 1):
            count += 1
            deficit = 2*h + 4*sum(1-v for v in s)
            poly = [F(0)] * (h + 2*len(s) + 1)
            poly[h::2] = a
            for j in range(len(s)+1):
                z = poly[h+2*j]
                nxt = (j+1)*poly[h+2*j+2] if j < len(s) else 0
                assert nxt >= (F(deficit - 2*h, 4)-j)*z
                assert nxt >= (total-F(j, 4))*z
        # The once-per-skew-pair list has h zeros, then sqrt(s) twice
        # per quartet. Products below skip the first h or h+2 slots.
        h2 = prod(s[1:])
        assert h2 * s[0] == a[0]
        for cut in (F(1, 128), F(1, 64)):
            low = [v for v in s if v <= cut]
            high = [v for v in s if v > cut]
            assert sum((1-v)/v for v in high) <= len(high)/cut
            remainder = a[1] - a[0]*sum((1-v)/v for v in high)
            assert remainder == (coeffs(low)[1]*prod(high) if low else 0)
            assert 0 <= remainder <= len(low)*h2
            assert cut*h2 <= a[0]+cut*remainder
            if low:
                assert (1-cut)*h2 <= remainder
    assert count == 924
    print(f"exact five-quartet lists with both parities: {count};"
          " two cutoffs, zero strata, ties and unit endpoints")


def constants():
    c = 12 * 4 * F(1, 16) / 60**2
    r = 6 * 4 * F(1, 16) / 60**2
    assert c == F(1, 1200) and r == F(1, 2400)
    assert 8*2*c < F(3, 25)**2
    assert (8-F(3, 25))**2 / (16*(104+4*r)) > F(1, 27)
    assert 3*(F(1, 27)-F(1, 64)) == F(37, 576) > F(1, 16)
    assert F(63, 64) < F(127, 128)**2
    print("rational HS and band constants verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Re-run without -O, assertions are required.")
    constants()
    stencil()
    free_ap()
    lists()
