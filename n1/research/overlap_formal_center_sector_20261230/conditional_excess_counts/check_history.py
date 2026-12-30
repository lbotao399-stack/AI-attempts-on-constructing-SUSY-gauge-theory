"""Exact finite checks for history.md. These are abstract conditional laws."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from sympy import Poly, QQ, diff, expand, factorint, symbols

Y = symbols('y')


def logs(terms):
    """Prime coefficients of a linear combination of real logs."""
    out = Counter()
    for weight, q in terms:
        assert q > 0
        for sign, n in [(1, q.numerator), (-1, q.denominator)]:
            for p, e in factorint(n).items():
                out[p] += weight*sign*e
    return {p: c for p, c in out.items() if c}


def score_ratio(rows, k, t):
    """Integrate d log Q exactly by verifying the score on every open bin."""
    assert all(a > 0 and sorted(sig) == list(sig)
               and (k == 0 or sig[k-1] == 0)
               for a, sig in rows)
    knots = sorted({F(0), t} | {s for _, sig in rows for s in sig if s <= t})
    ratio = F(1)
    for left, right in zip(knots, knots[1:]):
        mid = (left + right)/2
        den, num = 0, 0
        for weight, sig in rows:
            w = weight*prod(Y if x < mid else x for x in sig[k:])
            den += w
            num += (sum(x <= mid for x in sig)-k)*w
        assert expand(Y*diff(den, Y) - num) == 0
        P = Poly(den, Y, domain=QQ)
        assert P.eval(left) > 0
        ratio *= F(P.eval(right))/F(P.eval(left))
    return ratio


def endpoint(rows, k, y):
    return sum(weight*prod(max(s, y) for s in sig[k:]) for weight, sig in rows)


def check_transfer(h):
    # First two slots in each quartet are equal. Include extra exact
    # nullity, ties at t, histories with only one matched endpoint,
    # and histories outside one or both labels.
    t, r = F(1, 2), h+2
    gamma = [F(1, 2), F(1, 4), F(1, 8), F(1, 8)]
    def spectrum(k, *heights):
        slots = (F(0),)*k + tuple(sorted(F(x) for x in heights for _ in range(2)))
        return slots + (F(1),)*(12-len(slots))

    I = [[(F(1, 3), spectrum(h, F(1, 4), t)), (F(1, 6), spectrum(h, 0, F(2, 3)))],
         [(F(1, 2), spectrum(h, F(1, 5), F(1, 3)))],
         [(F(1, 2), spectrum(h, 0, 0))],
         [(F(1), spectrum(h, F(3, 5)))]]
    A = [[(F(1, 2), spectrum(r, F(1, 6)))],
         [(F(1, 3), spectrum(r, F(2, 5))), (F(1, 6), spectrum(r, 0))],
         [(F(1, 2), spectrum(r, F(2, 3)))], []]
    assert all(sum(x for x, _ in a+b) == 1 for a, b in zip(I, A))

    def joined(group):
        return [(w*g, sig) for g, rows in zip(gamma, group) for w, sig in rows]
    totals = [endpoint(joined(group), k, y)
              for group, k in [(I, h), (A, r)] for y in (F(0), t)]
    D = score_ratio(joined(I), h, t)/score_ratio(joined(A), r, t)
    L = t**(r-h)*totals[3]/totals[1]
    assert L*D == t**2*totals[2]/totals[0]
    ps, vals = [], []
    for i in range(4):
        q = [endpoint(group[i], k, y)
             for group, k in [(I, h), (A, r)] for y in (F(0), t)]
        p = [a/b for a, b in zip(q, totals)]
        ps.append(p)
        if not all(p):
            vals.append(None)
            continue
        Db = score_ratio(I[i], h, t)/score_ratio(A[i], r, t)
        Lb = t**(r-h)*q[3]/q[1]
        assert Db/D == p[1]*p[2]/(p[0]*p[3])
        assert Lb/L == p[3]/p[1]
        assert Db*Lb/(D*L) == p[2]/p[0]
        vals.append(Db)
    assert all(sum(g*p[j] for g, p in zip(gamma, ps)) == 1 for j in range(4))
    v = [min(F(1), *p) for p in ps]
    z = sum(g*a for g, a in zip(gamma, v))
    assert z > 0 and sum(x > 0 for x in v) == 2
    left, right = [], []
    for g, a, p, db in zip(gamma, v, ps, vals):
        if not a:
            assert db is None
            continue
        prob = g*a/z
        left.append((prob, db/D))
        right.extend((prob*sign, a/(z*x)) for sign, x in zip([1, -1, -1, 1], p))
    assert logs(left) == logs(right)
    for j in range(4):
        raw = sum(g*(p[j]-a)**2/p[j] for g, a, p in zip(gamma, v, ps) if p[j])
        renorm = sum(g*(a/z-p[j])**2/p[j] for g, a, p in zip(gamma, v, ps) if p[j])
        assert z**2*renorm == raw-(1-z)**2
    return z


def check_probe():
    # An exterior-dependent permutation of each uniform rank.
    # Under the tilt the observed ranks are no longer independent.
    G, P = Counter(), Counter()
    for x, a, b in product(range(2), repeat=3):
        pair = (a ^ x, b ^ x)
        g = F(1, 8)
        G[pair] += g
        P[pair] += g*F(1+a+b+4*(a == b), 4)
    assert set(G.values()) == {F(1, 4)} and sum(P.values()) == 1
    marg = [Counter(), Counter()]
    for pair, val in P.items():
        for j, a in enumerate(pair):
            marg[j][a] += val
    assert P[(0, 0)] != marg[0][0]*marg[1][0]
    joint = [(p, p/G[z]) for z, p in P.items()]
    parts = [(p, 2*p) for m in marg for p in m.values()]
    parts += [(p, p/(marg[0][a]*marg[1][b])) for (a, b), p in P.items()]
    assert logs(joint) == logs(parts)


def check_outlier():
    # A rare matched history can have arbitrarily large D_b despite
    # small global D. For I, one height t/2^q there and t elsewhere.
    # A has height t throughout. History probability is 1/q.
    for q in [8, 32, 128]:
        p = F(1, q)
        d_rare = 4**q                         # exp(D_b)
        d = 1/(1-p+p/d_rare)                 # exp(D)
        assert 1 < d <= 1+2*p
        assert d_rare/d > 2**q
        # Common density v cuts this history down exponentially.
        assert p*min(1, d/d_rare) < p/F(2**q)


if __name__ == '__main__':
    for h in [0, 1]:
        print('h', h, 'common mass', check_transfer(h))
    check_probe()
    check_outlier()
    print('signed endpoint identities, score polynomials, KL split, rare histories OK')
