"""Exact partial square-sums and the support-overlap recursion of (J2)."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb


def conditioned(d, l, q, weighted):
    # Enumerate designs including ordering. Apply the opposite density optionally.
    full = tuple(range(d))
    all_fields = list(product(range(q), repeat=d))
    designs = list(permutations(full, l))
    h = {}
    raw = {x:1+(sum((i+3)*v for i,v in enumerate(x))+x[0]*x[-1])%5 for x in all_fields}
    w = {x:Q(raw[x]*len(raw),sum(raw.values())) for x in all_fields}
    assert sum(r*r for r in w.values()) <= 2*len(raw)
    mult = 2 if weighted else 1
    budget = Q(4*l*(q*q if weighted else 1),d)
    for S in designs:
        f = {x: (-1)**((sum((i+1)*(j+2)*(x[i]+1) for j,i in enumerate(S)) +
                             x[S[0]]*x[S[-1]]+sum(S)) % 7)
             for x in all_fields}
        if weighted:
            sums = {}
            for x in all_fields:
                key=tuple(x[i] for i in S)
                sums[key]=sums.get(key,0)+w[x]
            f = {x:v*sums[tuple(x[i] for i in S)]/q**(d-l) for x,v in f.items()}
        components = {(): f}
        for i in S:
            parts = {}
            for A, values in components.items():
                avg = {}
                centered = {}
                for x in all_fields:
                    avg[x] = Q(
                        sum(values[x[:i]+(a,)+x[i+1:]] for a in range(q)),q)
                    centered[x] = values[x]-avg[x]
                parts[A] = avg
                parts[tuple(sorted(A+(i,)))] = centered
            components = parts
        for x in all_fields:
            assert sum(v[x] for v in components.values()) == f[x]
        for A, values in components.items():
            if A not in h:
                h[A] = {x:Q(0) for x in all_fields}
            for x in all_fields:
                h[A][x] += values[x]/len(designs)
    total = 0
    for k in range(1,l+1):
        a = Q(comb(l,k),comb(d,k))
        W = {x:sum(h[A][x]**2 for A in h if len(A)==k) for x in all_fields}
        for r in range(d+1):
            for I in combinations(full,r):
                # Check conditional bounds for all exposed sets and values.
                by_value = {}
                for x in all_fields:
                    key = tuple(x[i] for i in I)
                    if key not in by_value:
                        by_value[key] = [Q(0),Q(0)]
                    by_value[key][0] += sum(h[A][x]**2 for A in h
                                            if len(A)==k and set(I)<=set(A))
                    by_value[key][1] += W[x]
                for partial,whole in by_value.values():
                    assert partial <= q**(d-r)*mult*a*budget**r
                    assert whole <= q**(d-r)*mult*a*(1+budget)**r
                    total += 1
        for n in range(1,5):
            assert sum(z**n for z in W.values()) <= (
                sum(z**(n-1) for z in W.values())*mult*a*(1+budget)**(k*(n-1)))
    return total


if __name__ == '__main__':
    for b in [False,True]:
        print("Conditional overlap values weighted", b,
          sum(conditioned(*args,b) for args in [(5,3,2),(4,3,4)]))
