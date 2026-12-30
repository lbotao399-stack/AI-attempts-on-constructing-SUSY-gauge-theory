"""Exact finite overlap and tilt identities, without extrapolation in N."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod


def verify(q):
    d = 5
    # Correlated within-vector laws. Both a missing reading and full agreement occur.
    words = [(0,)*d, (1,)*d, (1,0,1,1,0), (1,0,1,0,0), (0,0,0,0,1)]
    if q == 4:
        words.extend([(3,3,0,2,2), (2,1,3,2,1)])
    ix = range(len(words))
    laws = []
    for parity in (0, 1):
        weights = [int(i != parity+1)*(1+(3*i+parity*i*i) % 7) for i in ix]
        laws.append([Q(w, sum(weights)) for w in weights])
    rows = list(product(ix, repeat=2))
    law = {(i,j): laws[0][i]*laws[1][j] for i,j in rows}
    assert sum(law.values()) == 1
    z = {(i,j): tuple(q*int(a == b)-1 for a,b in zip(words[i], words[j], strict=True))
         for i,j in rows}
    K = {r: z[r].count(q-1) for r in rows}
    assert K[0,1] == 0 and K[0,0] == d
    for r in range(2, 10):
        a = Q((q-1)**r-(-1)**r, q)
        b = (-1)**r + a
        assert max(abs(a), abs(b)) <= 2*q**(r-1)
        assert all(x**r == a*x+b for x in (-1, q-1))
    probs, mass, slopes, variances, ratios = [], [], [], [], []
    for m in range(d+1):
        weighted = {}
        for r in rows:
            W = Q(q**m * comb(K[r], m), comb(d, m))
            vec = z[r]
            direct = Q(sum(prod(1+v for v in sub) for sub in combinations(vec, m)),
                       comb(d, m))
            assert W == direct
            weighted[r] = W*law[r]
        p = sum(weighted.values())
        assert p > 0
        mass.append(p)
        probs.append({r: w/p for r,w in weighted.items() if w})
        if m < d:
            R = {r: Q(q*(k-m), d-m) for r,k in K.items()}
            ell = sum(w*R[r] for r,w in probs[m].items())
            slopes.append(ell)
            variances.append(sum(w*(R[r]-ell)**2 for r,w in probs[m].items()))
            ratios.append({r: x/ell for r,x in R.items()})
    assert mass[0] == 1
    for m in range(d):
        assert slopes[m] == mass[m+1]/mass[m]
        for r in rows:
            assert probs[m].get(r, 0)*ratios[m][r] == probs[m+1].get(r, 0)
        if m+1 < d:
            assert (slopes[m+1]-slopes[m])*(d-m-1) == (
                (d-m)*variances[m]/slopes[m]-(q-slopes[m]))

    tests = 0
    for x in (Q(1,4), Q(1)):
        # Threshold indicators include tied and zero cut endpoints.
        cut = [[min(x, Q((i+u)%5, 4)) for u in w] for i,w in enumerate(words)]
        U = [sum(ds) for ds in cut]
        V = [sum(v*v for v in ds) for ds in cut]
        for s in (1, 2):
            def score(rs):
                i,j = rs[0]
                if s == 1:
                    return U[i]-U[j]
                k,l = rs[1]
                return ((U[j]-U[l])**2-(U[i]-U[k])**2)/4-(V[j]-V[i])/2

            def tensor(m):
                pm = probs[m]
                return {rs: prod(pm[r] for r in rs) for rs in product(pm, repeat=s)}

            ft = tensor(0)
            scores = {rs: score(rs) for rs in ft}
            counts = {rs: tuple(K[r] for r in rs) for rs in ft}
            hist, totals = {}, {}
            for rs,w in ft.items():
                key = counts[rs]
                hist[key] = hist.get(key, Q(0))+w
                totals[key] = totals.get(key, Q(0))+w*scores[rs]
            h = {rs: totals[k]/hist[k] for rs,k in counts.items()}
            for m in range(d):
                cur, nxt = tensor(m), tensor(m+1)
                L = {rs: prod(ratios[m][r] for r in rs) for rs in cur}
                F = sum(w*scores[rs] for rs,w in cur.items())
                F_next = sum(w*scores[rs] for rs,w in nxt.items())
                assert F == sum(w*h[rs] for rs,w in cur.items())
                assert sum(w*(L[rs]-1)**2 for rs,w in cur.items()) == (
                    (1+variances[m]/slopes[m]**2)**s-1)
                assert F_next-F == sum(w*(L[rs]-1)*(h[rs]-F) for rs,w in cur.items())
                # Symmetrized covariance from conditional count states.
                agg = {}
                by_count = {}
                for rs,w in cur.items():
                    key = counts[rs]
                    agg[key] = agg.get(key,Q(0))+w
                    by_count[key] = L[rs], h[rs]
                split = [Q(0), Q(0)]
                for kk,p in agg.items():
                    for ll,r in agg.items():
                        distance = Q(q*sum(abs(i-j) for i,j in zip(kk,ll,strict=True)), d)
                        a,b = by_count[kk]
                        c,e = by_count[ll]
                        bounded = max(-distance, min(distance, b-e))
                        split[0] += p*r*(a-c)*bounded/2
                        split[1] += p*r*(a-c)*(b-e-bounded)/2
                assert sum(split) == F_next-F
                tests += 1
    return tests


print("P1-P4 and P7 exact overlap, slope and centered score checks", sum(verify(q) for q in (2,4)))
