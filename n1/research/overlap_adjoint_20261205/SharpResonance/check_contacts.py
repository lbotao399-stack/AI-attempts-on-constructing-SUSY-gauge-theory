"""Exact ordered contact, high pair and joint interpolation tests."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

common = run_path(str(Path(__file__).with_name("check_mass.py")))
check, pf, Model, sign = (common[k] for k in ("check", "pf", "Model", "sign"))


def skew(n, entries):
    def element(i, j):
        if i == j:
            return Q(0)
        if i < j:
            return entries.get((i, j), Q(0))
        return -entries.get((j, i), Q(0))
    return tuple(tuple(element(i,j) for j in range(n)) for i in range(n))


def restrict(A, I):
    return tuple(tuple(A[i][j] for j in I) for i in I)


def plus(A,B):
    return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(A,B))


def contract(rows,S):
    return tuple(tuple(sum(x*y*S[i][j] for i,x in enumerate(r) if x
                           for j,y in enumerate(s) if y) for s in rows) for r in rows)


def all_splits(I):
    for m in range(0,len(I)+1,2):
        for A in combinations(range(len(I)),m):
            B = tuple(i for i in range(len(I)) if i not in A)
            yield sign(A+B), tuple(I[i] for i in A), tuple(I[i] for i in B)


def test(zeros):
    M = Model(((Q(3,5),Q(4,5)),(Q(5,13),Q(12,13))),zeros,())
    # Slots 0 and 3 are corrected equations, 1, 4 are noisy elementary
    # ordinary slots, 2 and 5 are retained output. One elementary row
    # is also evaluated on the first positive-height projection.
    blank = (0,)*len(M.indices)
    rows = (blank, M.row(1,1,0), M.row(-1,3,1),blank,
            M.row(1,4,1), M.row(-1,5,0))
    # Include both chiralities so that the birth term can coexist
    # with the two equation-to-output contacts.
    def both(spin, left, right):
        return tuple(x+y for x,y in zip(M.row(1,left,spin), M.row(-1,right,spin)))
    eq = {0:both(1,5,1),3:both(0,2,3)}
    Cinv = skew(len(M.indices),{(2*i,2*i+1):Q(s) for i,s in enumerate(M.chi)})
    ell = tuple(eq[i] if i in eq else r for i,r in enumerate(rows))
    fine = contract(ell,Cinv)
    # A fixed connector entry at widths 3 and 9, with a=1/9.
    birth = Q(min(3,9)-1,18)
    terms = {(i,j):fine[i][j] for i,j in combinations(range(6),2)
             if not (i in eq and j in eq)}
    terms[1,4] += birth
    contacts = skew(6,terms)
    counter = False
    for cc in (None,Q(3,5)):
        raw = rows if cc is None else tuple(
            M.project(r,cc) if i==1 else r for i,r in enumerate(rows))
        for z in (Q(1,100),Q(1,50)):
            p,G = M.node(z)
            K = contract(raw,G)
            full = plus(contacts,K)
            # The high pair is taken from the propagating matrix only.
            H = contract(tuple(M.project(r,Q(3,5)) for r in raw),G)
            low = plus(full,tuple(tuple(-x for x in row) for row in H))
            @cache
            def pair(A):
                return pf(restrict(contacts,A))
            @cache
            def comp(A):
                return p*pf(restrict(K,A))
            for I in permutations(range(6)):
                actual = p*pf(restrict(full,I))
                price = sum(eps*pair(A)*comp(B) for eps,A,B in all_splits(I))
                check("ordered mixed and birth",price,actual)
                recovered = sum(eps*p*pf(restrict(H,A))*pf(restrict(low,B))
                                for eps,A,B in all_splits(I))
                check("joint high and low",recovered,actual)
                if I == tuple(range(6)):
                    # A single removed pair is a coefficient of the
                    # Pfaffian in its independent linear variable.
                    for i,j in combinations(range(6),2):
                        delta = skew(6,{(i,j):H[i][j]})
                        other = tuple(k for k in I if k not in (i,j))
                        value = sign((i,j)+other)*H[i][j]*p*pf(restrict(full,other))
                        check("isolated high sign",p*pf(plus(full,delta))-actual,value)
                    bad = dict(terms)
                    bad[1,4] -= birth
                    counter |= p*pf(plus(skew(6,bad),K)) != actual
    check("missing birth detected", counter, True)


def test_interpolation():
    # At two common nodes, extrapolation of a full product is linear
    # in the complete weight. Products of extrapolants differ.
    z1,z2 = Q(1,16), Q(1,4)
    weights = z2/(z2-z1),-z1/(z2-z1)
    lin = lambda f: sum(w*f(z) for z,w in zip((z1,z2),weights))
    check("same node",lin(lambda z:(1+z)*(1-z)),1+z1*z2)
    check("independent nodes rejected",lin(lambda z:1+z)*lin(lambda z:1-z)!=1+z1*z2,True)
    for c,s in ((Q(3,5),Q(4,5)),(Q(5,13),Q(12,13)),(Q(7,25),Q(24,25))):
        for k in range(1,101):
            R = c/(k+1)
            check("high analytic radius",(c*s+R*s*s)/(c*c-R*R*s*s)<=2/c,True)
            check("high difference majorant",
                  (c*s+R*s*s)/(c*c-R*R*s*s)-s/c<=2*R/c**2,True)
            check("polar multiplier", R/c*s<=R/c,True)


if __name__ == "__main__":
    for sector in ((),(1,-1),(1,1),(-1,-1)):
        test(sector)
    test_interpolation()
    counts = common['counts']
    print(dict(sorted(counts.items())))
    print(sum(counts.values()),"checks passed")
