#!/usr/bin/env python3
"""Exact checks of the stopped matchings, signs and two window prices."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, prod
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BASE = "c1a25f45a8171aa6b684b414a522be67e27e27d5"
PRIOR = "a14f7f480799c02ed0c1d32782157f4a97e6991d"
counts = Counter()


def check(group, condition):
    if not condition:
        raise AssertionError(group)
    counts[group] += 1


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def pins():
    old = HERE.parent / "PositiveRadius"
    check("historical tree", git("rev-parse", f"{BASE}:{old.relative_to(ROOT)}").decode().strip() == PRIOR)
    targets = [old / f"{name}.md" for name in ("law", "ordinary", "heights")]
    targets.extend(HERE.parent / name for name in [
        "overlap_ap_raw_dec25.md", "overlap_division_retained_dec24.md",
        "overlap_joint_schedule_variation_dec26.md"])
    for path in targets:
        check("source files", git("show", f"{BASE}:{path.relative_to(ROOT)}") == path.read_bytes())


def matching_counts():
    # The recurrence only inspects whether a slot has a mark, not its
    # type. Break its count into the two marking types after enumeration.
    for b in range(9):
        for q in range(5):
            total = Counter()
            for marks in range(1 << b):
                @lru_cache(None)
                def visit(left):
                    active = left & marks
                    if not active:
                        return Counter({(0, 0): 1})
                    first = active & -active
                    rest = left ^ first
                    scan = rest
                    result = Counter()
                    while scan:
                        other = scan & -scan
                        scan ^= other
                        output = int(other >= 1 << b)
                        for (j, h), count in visit(rest ^ other).items():
                            result[j+1-output, h+output] += count
                    return result

                for (j, h), count in visit((1 << (b+q))-1).items():
                    i = b-2*j-h
                    choose = comb(b, 2*j)*prod(range(1,2*j,2))*comb(b-2*j,h)*comb(q,h)*factorial(h)
                    check("partial matching", 0 <= count <= choose)
                    check("factorial cancellation", choose*factorial(i)*2**j*factorial(j)
                          == factorial(b)*comb(q,h))
                    total[j,h] += count*2**marks.bit_count()
                visit.cache_clear()
            for j in range(1+b//2):
                for h in range(min(q,b-2*j)+1):
                    i = b-2*j-h
                    # Per exposed ordinary-ordinary pair there are eight
                    # pairs of marking types other than (absent,absent).
                    check("marking types", total[j,h]*factorial(i)*2**j*factorial(j)
                          == factorial(b)*comb(q,h)*8**j*2**h)


def partial_signs():
    # Full Pfaffian expanded at the first position vs the stopped
    # expansion in a nonconsecutive ordered selection of marked rows.
    for b in range(1, 9):
        for q in range(5):
            n = b+q
            basis = tuple(range(n))
            edges = {(i,j): ((3*i+2)*(5*j+1)+3*i*j*j+11) % 41 - 20
                     for i in basis for j in basis if i < j}

            def entry(i,j):
                return edges[i,j] if i < j else -edges[j,i]

            @lru_cache(None)
            def pf(indices):
                if not indices:
                    return 1
                return sum((-1)**(s-1)*entry(indices[0],indices[s])*
                           pf(indices[1:s]+indices[s+1:]) for s in range(1,len(indices)))

            full = pf(basis)
            for marks in range(1, 1 << b):
                @lru_cache(None)
                def stopped(left):
                    slot = next((i for i,x in enumerate(left) if marks & (1 << x)),None)
                    if slot is None:
                        return pf(left)
                    x = left[slot]
                    other = left[:slot]+left[slot+1:]
                    return sum((-1)**(slot+j)*entry(x,y)*stopped(other[:j]+other[j+1:])
                               for j,y in enumerate(other))
                check("stopped signs", stopped(basis) == full)
                stopped.cache_clear()
            pf.cache_clear()


def prices():
    # z plays the role of log(y), t the deterministic row improvement.
    for a in (Q(1,100), Q(1,10000)):
        for z in (Q(2),Q(3),Q(7),Q(17)):
            for t in (1,2,8,32):
                for rho in (Q(1,8),Q(1,64),Q(1,1024)):
                    m = a*rho
                    cut = z/t
                    grid = {Q(0), 1/a, cut, rho*rho/cut}
                    grid.update(Q(k,256) for k in range(1,257))
                    for x in grid:
                        if x > 1/a:
                            continue
                        c = a*x
                        d2 = m*m+(1-m*m)*c*c
                        check("true massive floor", d2 >= max(m*m,c*c) > 0)
                        opposite = a*c/d2
                        same = a*m*(1-c*c)/d2
                        if x <= rho*rho/cut or x >= cut:
                            check("opposite support", 0 <= opposite <= 1/cut)
                        if x*x >= rho*cut:
                            check("equal support", 0 <= same <= 1/cut)

    # Check the equal and opposite block bounds on the exact real GW model.
    test = runpy.run_path(str(HERE/"check_exact.py"))
    data = [(0,1),(Q(3,5),Q(4,5)),(Q(3,5),Q(4,5)),(1,0)]
    for m in (Q(1,2),Q(1,19),Q(1,113)):
        _, projs, inverse_charge, _, _, centered = test["frame"](data,m)
        rows = test["data_rows"](16,8)
        for v in rows:
            for u in rows[:2]:
                for c,e in projs.items():
                    d2 = c*c + m*m*(1-c*c)
                    x = test["mv"](e,v)
                    y = test["mv"](e,u)
                    for left in (0,1):
                        for right in (0,1):
                            f = tuple(val if i%4//2 == left else 0 for i,val in enumerate(x))
                            g = tuple(val if i%4//2 == right else 0 for i,val in enumerate(y))
                            p = test["mv"](inverse_charge,g)
                            value = test["dot"](f,test["mv"](centered,p))
                            cap = (m*(1-c*c) if left == right else c)/d2
                            check("projected line", value**2 <= cap**2*test["norm2"](f)*test["norm2"](g))


def exponents():
    eps = Q(1,10**9)
    for k in list(range(151))+[10**6,10**100]:
        for i in sorted({0, k//2, k, k+1, 2*k+1, 3*k+11}):
            if i <= k:
                check("short uncut remainder", k+Q(i,2) <= Q(3*k,2))
                check("short exponent", Q(1,2000)-Q(3,12000) == Q(1,4000) > 3*eps/4)
            else:
                check("long uncut remainder", eps*i-eps*k/4 >= 3*eps*i/4 >= 3*eps/4)


if __name__ == "__main__":
    pins()
    matching_counts()
    partial_signs()
    prices()
    exponents()
    for name, number in sorted(counts.items()):
        print(name, number)
    print("PASS", sum(counts.values()), "window checks")
