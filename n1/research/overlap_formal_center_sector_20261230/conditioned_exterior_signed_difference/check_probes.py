"""Rational count-path checks. Finite identities only."""
from fractions import Fraction as Q
from math import comb, prod


def total(function, indices):
    return sum(function(t) for t in indices)


def vecsum(function, indices):
    return tuple(map(sum, zip(*(function(t) for t in indices), strict=True)))


def scale(s, a):
    return tuple(s*x for x in a)


def difference(a, b):
    return tuple(x-y for x, y in zip(a, b, strict=True))


def ac(a):
    # Vectors are increments of ramps on equal intervals with value zero at zero.
    return sum(map(abs, a))


def profile(i):
    left = [[4, 3], [1, 2, 4], [4, 1, 3, 3], [2, 0], [4, 4], [0, 2, 1]][i]
    right = [[3, 1], [4, 2], [1, 1], [2, 3, 4], [2, 3], [4, 4, 4]][i]
    return tuple(Q(sum(v > j for v in left)-sum(v > j for v in right), 4)
                 for j in range(4))


def orthogonal_remainder(pairs, v, base, nu, t, cutoff):
    def inner(a, b):
        return sum(nu[e]*a[e]*b[e] for e in pairs)

    rows = []
    for i in range(cutoff):
        vec = {e: base[e]*v[e]**i/nu[e] for e in pairs}
        for b in rows:
            c = inner(b, vec)/inner(b, b)
            vec = {e: vec[e]-c*b[e] for e in pairs}
        if inner(vec, vec):
            rows.append(vec)
    result = {e: [] for e in pairs}
    for j in range(4):
        orig = {e: t[e][j] for e in pairs}
        vec = orig.copy()
        for b in rows:
            c = inner(b, vec)/inner(b, b)
            vec = {e: vec[e]-c*b[e] for e in pairs}
        assert inner(vec, vec) <= inner(orig, orig)
        for i in range(cutoff):
            assert sum(base[e]*v[e]**i*vec[e] for e in pairs) == 0
        for e in pairs:
            result[e].append(vec[e])
    return result


def check(q):
    ref = 5000
    d, alpha = q*ref, Q(1, 8)
    K = [ref*k//100 for k in (80, 90, 100, 108, 110, 120)]
    D = {k: Q(q*k, d)-1 for k in K}
    assert max(map(abs, D.values())) <= 2*alpha
    h = dict(zip(K, map(profile, range(len(K))), strict=True))
    pairs = [(k, l) for k in K for l in K if k > l]
    gap = {(k, l): D[k]-D[l] for k, l in pairs}
    z = {(k, l): (1+D[k])*(1+D[l]) for k, l in pairs}
    assert len(set(z.values())) < len(pairs)  # different pairs in one product fiber
    z0 = (1-2*alpha)**2
    v = {e: (z[e]-z0)/(8*alpha) for e in pairs}
    assert all(0 <= x <= 1 for x in v.values())
    A = {(k,l): difference(h[k], h[l]) for k,l in pairs}
    T = {e: scale(max(Q(0), 1-gap[e]/ac(A[e])), A[e]) if ac(A[e]) else A[e]
         for e in pairs}

    anchor, last = 1, 6
    prob = dict(zip(K, (1, 3, 5, 7, 1, 4), strict=True))
    P, mu = {}, {}
    for m in range(last+1):
        w = {k: Q(prob[k]*q**m*comb(k, m), sum(prob.values())*comb(d, m)) for k in K}
        P[m] = sum(w.values())
        mu[m] = {k: w[k]/P[m] for k in K}

    def mean(m):
        return vecsum(lambda k: scale(mu[m][k], h[k]), K)

    coeff = {}
    nu = dict.fromkeys(pairs, Q(0))
    base = {(k, l): gap[k,l]*mu[anchor][k]*mu[anchor][l] for k,l in pairs}
    err = 16*alpha*q*last**2/d
    for m in range(anchor, last):
        b = Q(d, d-m)*P[m]/P[m+1]
        a = P[anchor]/P[m]*prod(Q(d-q*u, d-u) for u in range(anchor, m))
        coeff[m] = b*a*a
        flow = {(k,l): b*mu[m][k]*mu[m][l]*gap[k,l] for k,l in pairs}
        assert vecsum(lambda e: scale(flow[e], A[e]), pairs) == difference(
            mean(m+1), mean(m))
        for u in K:
            assert sum(flow[k,l] for k,l in pairs if l < u <= k) == sum(
                mu[m+1][k]-mu[m][k] for k in K if k >= u)
        for e in pairs:
            nu[e] += flow[e]
            assert abs(1-coeff[m]*z[e]**(m-anchor)*base[e]/flow[e]) <= err
    assert sum(nu[e] for e in pairs) > 0
    for cutoff in (1, 2, 3, last-anchor):
        pred = {}
        for i in range(cutoff):
            pred[i] = total(
                lambda m: coeff[m]*comb(m-anchor, i)*z0**(m-anchor-i)*(8*alpha)**i,
                range(anchor+i, last))
        for e in pairs:
            frozen = sum(coeff[m]*z[e]**(m-anchor) for m in range(anchor,last))
            approx = sum(pred[i]*v[e]**i for i in range(cutoff))
            assert 0 <= approx <= frozen
            assert frozen-approx <= frozen * comb(last-anchor-1, cutoff) * (
                8*alpha*v[e]/z[e])**cutoff
        remainder = orthogonal_remainder(pairs, v, base, nu, T, cutoff)
        mass = sum(nu.values())
        sq = sum(nu[e]*sum(y*y for y in T[e]) for e in pairs)
        for M in range(anchor+1, last+1):
            actual = {(k,l): sum(Q(d, d-m)*P[m]/P[m+1]*mu[m][k]*mu[m][l]*gap[k,l]
                                  for m in range(anchor, M)) for k,l in pairs}
            cost = ac(vecsum(lambda e: scale(actual[e], remainder[e]), pairs))
            ratio = err+(1+err)*max(
                comb(M-anchor-1, cutoff)*(8*alpha*v[e]/z[e])**cutoff for e in pairs)
            assert cost**2 <= 4*ratio**2*mass*sq

    u = {k: (D[k]+2*alpha)/(4*alpha) for k in K}
    moments = [sum(mu[anchor][k]*u[k]**j for k in K) for j in range(last+2)]
    mixed = [vecsum(lambda k: scale(mu[anchor][k]*u[k]**j, h[k]), K)
             for j in range(last+2)]
    b = {(0, 0): Q(1)}
    for i in range(last):
        lhs = vecsum(lambda e: scale(base[e]*v[e]**i, A[e]), pairs)
        rhs = vecsum(lambda rs: scale(4*alpha*b[rs], difference(
            scale(moments[rs[1]], mixed[rs[0]+1]),
            scale(moments[rs[1]+1], mixed[rs[0]]))), b)
        assert lhs == rhs
        B = sum(base[e]*gap[e]*v[e]**i for e in pairs)
        assert B == 16*alpha**2*sum(x*(moments[r+2]*moments[s] -
                                         moments[r+1]*moments[s+1])
                                    for (r,s),x in b.items())
        assert ac(difference(lhs,vecsum(lambda e: scale(base[e]*v[e]**i,T[e]),pairs))) <= B
        new = {}
        for (r,s),x in b.items():
            for y, inc in [((r+1,s),(1-2*alpha)/2),((r,s+1),(1-2*alpha)/2),
                           ((r+1,s+1),2*alpha)]:
                new[y] = new.get(y, Q(0)) + x*inc
        b = new
        assert sum(b.values()) == 1
    for m in range(anchor,last+1):
        r = m-anchor
        w = [comb(r,i)*(1-2*alpha)**(r-i)*(4*alpha)**i*moments[i] for i in range(r+1)]
        mixed_mean = vecsum(lambda i: scale(w[i]/(sum(w)*moments[i]), mixed[i]),
                            range(r+1))
        tilts = {k: mu[anchor][k]*(1+D[k])**r for k in K}
        direct = vecsum(lambda k: scale(tilts[k]/sum(tilts.values()), h[k]), K)
        assert mixed_mean == direct
        assert ac(difference(mixed_mean, mean(m))) <= 4*max(map(ac,h.values()))*err
        for cutoff in range(1,r+2):
            assert sum(i*x for i,x in enumerate(w[:cutoff])) <= 8*r*alpha*sum(w[:cutoff])

    return len(pairs), len(range(anchor,last))*4


print("D1-D6 and D8-D9 pairs, projection and one-copy tests",
      [check(q) for q in (2, 4, 8)])
