#!/usr/bin/env python3
"""Exact tests for sparse row replacements, spectral flags and bad sets."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
core = runpy.run_path(str(HERE / "check_exact.py"))
frame, plans, mm, mv, dot, add, transpose, norm2 = (
    core[x] for x in ("frame", "plans", "mm", "mv", "dot", "add", "transpose", "norm2"))
counts = Counter()


def check(group, ok):
    if not ok:
        raise AssertionError(group)
    counts[group] += 1


def arrays(z, projectors, raw, charge, inverse, centered, m):
    n = len(z)
    bank = {}
    for c, p in projectors.items():
        f = [mv(p, v) for v in z]
        iv = [mv(p, mv(transpose(inverse), v)) for v in z]
        for i in range(n):
            check("unit contraction", norm2(f[i]) <= norm2(iv[i]))
            check("center contraction", norm2(add(iv[i], f[i], -1)) <= norm2(iv[i]))
        for i, j in product(range(n), repeat=2):
            a = dot(f[i], mv(raw, z[j]))
            b = dot(f[i], mv(charge, z[j]))
            e = (1-m) * dot(f[i], mv(centered, mv(charge, z[j])))
            check("physical split", a == b+e)
            for flag, value in enumerate((0, b, e, a)):
                check("simultaneous cap", value**2 <= norm2(iv[i])*norm2(f[j]))
                bank[c, i, j, flag] = value
    for (c, i, j, flag), x in bank.items():
        check("flag skew", x == -bank[c, j, i, flag])
    return bank


def draw(spec, m, history):
    _, projectors, charge, raw, inverse, centered = frame(spec, m)
    n = len(raw)
    # Rational unit vectors in the original c=0 and c=1 blocks.
    t = tuple(range(1, len(spec)+1))
    def basis(a, b):
        return tuple((int(i//4 == a)-Q(2*t[i//4]*t[a], norm2(t))) * int(i%4 == b)
                     for i in range(n))
    unit = [basis(0, 0), basis(len(spec)-1, 2)]
    for j in range(2):
        check("endpoint", norm2(unit[j]) == 1 and mv(projectors[j], unit[j]) == unit[j])
    old = tuple(tuple(Q(((i+1)*5+(j+1)*7+i*j*3) % 9 - 4, 48) for j in range(n))
                for i in range(6))
    shifts = [Q(1, 17*(history+1)), Q(0), Q(0), Q(-history, 97), Q(0), Q(0)]
    new = tuple(add(v, unit[i%2], shifts[i]) for i, v in enumerate(old))
    differences = [abs(x)/(1 if i%2 else m) for i, x in enumerate(shifts)]
    for i in range(6):
        check("actual row budget", norm2(old[i]) <= 1 and norm2(new[i]) <= 1)
        check("changed rows", norm2(mv(transpose(inverse), add(old[i], new[i], -1)))
              == differences[i]**2)
    x, y = [arrays(z, projectors, raw, charge, inverse, centered, m) for z in (old, new)]
    heights = list(projectors)
    for v, u in product(range(6), repeat=2):
        value = sum(max(abs(x[c,v,u,f]-y[c,v,u,f]) for f in range(4)) for c in heights)
        check("all flags per height", value <= differences[v]+differences[u])
        for bank in (x, y):
            check("all flags per line", sum(max(abs(bank[c,v,u,f]) for f in range(4))
                                               for c in heights) <= 1/m)
    readings = []
    for d in range(4):
        pairings = plans(tuple(range(2*d)))
        limit = len(pairings)*sum(differences[:2*d])*(1/m)**max(d-1, 0)
        costs = []
        for selector in range(8):
            cells = defaultdict(int)
            absolute = 0
            for index, (sign, pairs) in enumerate(pairings):
                check("permutation of ends", sorted(i for p in pairs for i in p) == list(range(2*d)))
                line_total = 0
                for labels in product(range(len(heights)), repeat=d):
                    def entry(bank, j):
                        v,u = pairs[j]
                        l = labels[j]
                        flag = (selector if selector < 4 else
                                (selector+index+v+u*3+history+l*j+l) % 4)
                        return bank[heights[l],v,u,flag]
                    a,b = [tuple(entry(bank, j) for j in range(d)) for bank in (x,y)]
                    delta = prod(a)-prod(b)
                    change = sum(prod(b[:j])*(a[j]-b[j])*prod(a[j+1:]) for j in range(d))
                    check("signed telescope", change == delta)
                    weight = (-1)**(index + len(set(labels)) + history)
                    cell = (sum(labels) % 2, (history + index + max(labels, default=0)) % 3)
                    cells[cell] += sign*weight*delta
                    line_total += abs(delta)
                check("one matching", line_total <= sum(differences[:2*d])*(1/m)**max(d-1,0))
                absolute += line_total
            amount = sum(map(abs, cells.values()))
            check("joint cells", amount <= absolute <= limit)
            costs.append(amount)
        readings.append((limit, max(costs)))
    weight = (history+1)*prod(c*c+m*m*(1-c*c) for c,_ in spec)
    return weight, readings, differences


def main():
    for m in (Q(1,5), Q(1,51), Q(1)):
        data = [[(0,1), (Q(3,5),Q(4,5)), (1,0)],
                [(0,1), (Q(5,13),Q(12,13)), (1,0)],
                [(0,1), (0,1), (1,0)]]
        law = [draw(spec, m, j) for j, spec in enumerate(data)]
        z = sum(w for w, _, _ in law)
        law = [(w/z, obs, dif) for w, obs, dif in law]
        check("probability", z > 0 and sum(w for w, _, _ in law) == 1)
        for j in range(6):
            first = sum(w*dif[j] for w, _, dif in law)
            second = sum(w*dif[j]**2 for w, _, dif in law)
            check("second moment", first**2 <= second)
            check("unchanged budget", (first == second == 0) == (j not in (0,3)))
        for d in range(4):
            cap = sum(w*obs[d][0] for w, obs, _ in law)
            value = sum(w*obs[d][1] for w, obs, _ in law)
            check("integral", value <= cap)
            check("empty difference", bool(cap) == bool(d))
            for eps in [Q(1),Q(1,1000),cap*2+1]+[obs[d][0] for _, obs, _ in law if obs[d][0]]:
                bad = sum(w for w, obs, _ in law if obs[d][0] >= eps)
                check("common exception", eps*bad <= cap)
                check("strict outside", all(obs[d][1] < eps for _, obs, _ in law if obs[d][0] < eps))

        # One changed row on a kernel block attains the coefficient of its
        # own inverse strength. A strictly smaller factor would be false.
        _, p, j, raw, inv, _ = frame([(0,1),(0,1)], m)
        f = core["unit"](8, 0)
        h = mv(transpose(j), f)
        check("sharp coefficient", abs(dot(mv(p[0], f), mv(raw, h))) == 1/m and
              norm2(mv(transpose(inv), f)) == (1/m)**2 and norm2(h) == 1)
    for name, number in sorted(counts.items()):
        print(name, number)
    print("PASS", sum(counts.values()), "envelope checks")


if __name__ == "__main__":
    main()
