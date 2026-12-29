#!/usr/bin/env python3
"""Independent rational examples. No eigenvalue threshold rounding."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod
from random import Random

counts = Counter()
random = Random(3051628)


def check(group, fact):
    if not fact:
        raise AssertionError(group)
    counts[group] += 1


def transpose(a):
    return tuple(zip(*a))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def mv(a, x):
    return tuple(dot(r, x) for r in a)


def mm(a, b):
    bt = transpose(b)
    return tuple(mv(bt, r) for r in a)


def combine(x, a, y, b):
    return tuple(tuple(x * v + y * w for v, w in zip(r, s, strict=True))
                 for r, s in zip(a, b, strict=True))


def diagonal(values):
    return tuple(tuple(v if i == j else 0 for i in range(len(values)))
                 for j, v in enumerate(values))


def block_diag(parts):
    size = sum(map(len, parts))
    offset = 0
    a = []
    for block in parts:
        for row in block:
            a.append((0,) * offset + row + (0,) * (size - offset - len(row)))
        offset += len(block)
    return tuple(a)


def unit(n, i):
    return tuple(int(j == i) for j in range(n))


def add(a, b, w=1):
    return tuple(x + w*y for x, y in zip(a, b, strict=True))


def norm2(x):
    return dot(x, x)


def frame(data, m):
    """Exact normal GW blocks, conjugated by a rational orthogonal frame.
    Mix whole four-component blocks including the two chiralities."""
    n = 4 * len(data)
    eye = diagonal([1]*n)
    t = tuple(range(1, len(data)+1))
    o = tuple(tuple(int(i == j) - Q(2*t[i]*t[j], norm2(t)) for j in range(len(t)))
              for i in range(len(t)))
    w = tuple(tuple(o[i//4][j//4] if i % 4 == j % 4 else 0 for j in range(n))
              for i in range(n))

    def transform(a):
        return mm(w, mm(a, transpose(w)))

    def block(c, b):
        check("unit circle", c*c+b*b == 1)
        s, r = c*c, c*b
        return ((s, 0, r, 0), (0, s, 0, r), (-r, 0, s, 0), (0, -r, 0, s))

    d = transform(block_diag([block(*cb) for cb in data]))
    e = {c: transform(diagonal([int(k == c) for k, _ in data for _ in range(4)]))
         for c in sorted({k for k, _ in data})}
    a = combine(m, eye, 1-m, d)
    h = mm(transpose(d), d)
    cmat = block_diag([((0,-1,0,0),(1,0,0,0),(0,0,0,1),(0,0,-1,0))]*len(data))
    j = transpose(cmat)
    majorana = mm(cmat, a)
    check("GW and charge", mm(w, transpose(w)) == eye)
    check("GW and charge", mm(j, cmat) == eye)
    check("GW and charge", combine(Q(1, 2), d, Q(1, 2), transpose(d)) == h == mm(d, transpose(d)))
    check("GW and charge", combine(m*m, eye, 1-m*m, h) == mm(transpose(a), a))
    check("GW and charge", transpose(majorana) == combine(-1, majorana, 0, eye))
    squares = {c: c*c + m*m*(1-c*c) for c in e}
    check("ordered heights", list(squares.values()) == sorted(squares.values()))
    if m != 1:
        check("ordered heights", len(set(squares.values())) == len(e))
    res = diagonal([0]*n)
    for c, p in e.items():
        check("whole projectors", mm(p, h) == combine(c*c, p, 0, eye))
        check("whole projectors", mm(p, j) == mm(j, transpose(p)))
        for k, r in e.items():
            check("whole projectors", mm(p, r) == combine(int(k == c), p, 0, eye))
        res = combine(1, res, 1, p)
    check("whole projectors", res == eye)
    if not m:
        return majorana, e, j
    inv = diagonal([0]*n)
    for c, p in e.items():
        inv = combine(1, inv, Q(1)/squares[c], mm(p, transpose(a)))
    k = mm(combine(1, eye, -1, d), inv)
    raw = mm(inv, j)
    check("inverse and center", mm(majorana, raw) == eye == mm(raw, majorana))
    check("inverse and center", combine(1, eye, 1-m, k) == inv)
    check("inverse and center", combine(Q(1,2), k, Q(1,2), transpose(k)) ==
          combine(m, mm(k, transpose(k)), 0, eye))
    for c, p in e.items():
        for k2, p2 in e.items():
            check("two endpoints", mm(mm(p, raw), transpose(p2)) ==
                  combine(int(c == k2), mm(p, raw), 0, eye))
    return majorana, e, j, raw, inv, k


def append(word, i):
    bit = 1 << i
    if word & bit:
        return 0, word
    return (-1)**((word >> i).bit_count()), word | bit


def top(a, rows):
    """Direct exterior multiplication, independent of the pairing recursion."""
    n = len(a)
    value = {0: 1}
    for row in rows:
        out = defaultdict(int)
        for mask, x in value.items():
            for i, y in enumerate(row):
                if x and y and not mask & (1 << i):
                    sign, key = append(mask, i)
                    out[key] += sign * x * y
        value = out
    for i in range(n):
        for j in range(i+1, n):
            if not a[i][j]:
                continue
            out = defaultdict(int)
            for mask, x in value.items():
                if x and not mask & ((1 << i) | (1 << j)):
                    s, key = append(mask, i)
                    r, final = append(key, j)
                    out[final] += s*r*x*a[i][j]
            for mask, x in out.items():
                value[mask] = value.get(mask, 0) + x
    return value.get((1 << n)-1, 0)


@lru_cache(None)
def plans(f):
    if not f:
        return ((1, ()),)
    a, u, v = f[:-2], f[-2], f[-1]
    result = [(s, ((v,u),)+r) for s,r in plans(a)]
    for j, z in enumerate(a):
        result.extend((-s, ((v,z),)+r) for s,r in plans(a[:j]+(u,)+a[j+1:]))
    return tuple(result)


def data_rows(n, k):
    return tuple(tuple(random.randint(-2, 2) for _ in range(n)) for _ in range(k))


def exterior_cases():
    data = [(Q(0), Q(1)), (Q(3,5), Q(4,5))]
    n = 8
    a0, e0, _ = frame(data, Q(0))
    kernel_rows = tuple(e0[0][j] for j in range(4))
    check("zero saturation", top(a0, ()) == 0 and top(a0, kernel_rows) != 0)
    check("zero saturation", top(a0, kernel_rows[:2]) == 0)
    for m in (Q(1,7), Q(1,3), Q(1)):
        a, e, j, raw, inv, k = frame(data, m)
        p = top(a, ())
        # Relative orientation here is fixed by two identical charge blocks.
        check("one Pfaffian", p == prod(c*c + m*m*(1-c*c) for c,_ in data))
        for degree in range(10):
            rows = data_rows(n, degree)
            exact = top(a, rows)
            if degree % 2:
                check("odd degree", exact == 0)
            else:
                matrix = mm(mm(rows, raw), transpose(rows)) if rows else ()
                terms = plans(tuple(range(degree)))
                val = sum(s*prod(matrix[v][u] for v,u in pairs) for s,pairs in terms)
                check("one Pfaffian", exact == p*val)
                check("pairing count", len(terms) == prod(range(1, degree, 2)))
            if degree > 1:
                check("alternation", top(a, (rows[1], rows[0])+rows[2:]) == -exact)
                check("repetition", top(a, (rows[1],)+rows[1:]) == 0)
        for ell in (Q(1), Q(1,2), Q(2,3)):
            spacing = ell**2
            for degree in (0, 2, 4, 6, 8):
                f = data_rows(n, degree+2)
                fields = tuple(tuple(ell**5*x for x in row) for row in f[:-1])
                g = f[-1]
                dual = tuple(ell**3*x for x in mv(transpose(j), g))
                eq = mv(transpose(a), dual)
                h, u = fields[:-1], fields[-1]
                check("spacing fourth power",
                      dot(dual, u) == spacing**4*dot(g, mv(j, f[-2])))
                contact = dot(dual, u)*top(a,h)
                for i, v in enumerate(h):
                    contact -= dot(dual,v)*top(a, h[:i]+(u,)+h[i+1:])
                check("all incident signs", top(a,fields+(eq,)) == contact)


def price_cases():
    # The repeated nontrivial height is deliberately retained as one block.
    cases = [[(0,1),(Q(3,5),Q(4,5)),(Q(3,5),Q(4,5)),(1,0)],
             [(0,1),(Q(5,13),Q(12,13)),(Q(4,5),Q(3,5)),(1,0)]]
    histories = []
    for idx, data in enumerate(cases):
        n = len(data)*4
        m = Q(1,17)
        a, projectors, j, raw, inv, k = frame(data,m)
        heights = tuple(projectors)
        check("height multiplicity", len(heights) == 3+idx)
        check("repeated projector", sum(projectors[heights[1]][i][i] for i in range(n))
              == (8 if idx == 0 else 4))
        z = data_rows(n, 12)
        plus = tuple(tuple(t if i%4 < 2 else 0 for i,t in enumerate(v)) for v in z)
        minus = tuple(add(v,h,-1) for v,h in zip(z,plus,strict=True))
        it = transpose(inv)
        for x in z:
            y = mv(transpose(k),x)
            check("exact positive reading", dot(y,x) == m*norm2(y))
            check("exact row conversion", norm2(mv(it,x)) == norm2(x) + (1-m*m)*norm2(y))
            check("spectral Parseval", sum(norm2(mv(p,x)) for p in projectors.values()) == norm2(x))
        rows = []
        for x, y in zip(minus, plus, strict=True):
            vx, uy = mv(it,x), mv(it,y)
            vals = []
            for c,p in projectors.items():
                v = dot(mv(p,x), mv(raw,y))
                vals.append(abs(v))
                check("opposite contact zero", dot(mv(p,x),mv(j,y)) == 0)
                check("opposite bin", v*v <= ((1-m)*c)**2*norm2(mv(p,vx))*norm2(mv(p,uy)))
                check("moving window", sum(vals)**2 <= ((1-m)*c)**2*norm2(vx)*norm2(uy))
            check("kernel zero", vals[0] == 0)
            rows.append((vx,uy,vals))
        old = z[:6]
        new = tuple(add(v, unit(n, i+idx), Q((-1)**i,113)) for i,v in enumerate(old))
        prices = {}
        xbins, ybins = {}, {}
        for f, target in ((old,xbins),(new,ybins)):
            for c,p in projectors.items():
                target[c] = mm(f,mm(mm(p,raw),transpose(f)))
            for i,jj in product(range(6),repeat=2):
                val = sum(abs(target[c][i][jj]) for c in heights)
                check("counting norm", val**2 <= norm2(mv(it,f[i]))*norm2(f[jj]))
        for i,jj in product(range(6),repeat=2):
            prices[i,jj] = sum(abs(xbins[c][i][jj]-ybins[c][i][jj]) for c in heights)
            # Square the nonnegative part before the second squaring.
            aa = norm2(mv(it,add(old[i],new[i],-1)))*norm2(old[jj])
            bb = norm2(mv(it,add(old[jj],new[jj],-1)))*norm2(new[i])
            check("two changes", max(0,prices[i,jj]**2-aa-bb)**2 <= 4*aa*bb)
        d = 3
        roster = plans(tuple(range(2*d)))
        signed = defaultdict(int)
        full = grouped = raw_error = total = 0
        for p,(sign,pairs) in enumerate(roster):
            bins = defaultdict(int)
            unit_test = mixed = total_p = 0
            for h in product(heights,repeat=d):
                x, y = [[ar[c][i][jj] for c,(i,jj) in zip(h,pairs,strict=True)]
                        for ar in (xbins,ybins)]
                delta = sign*(prod(x)-prod(y))
                bound = sum(abs(x[i]-y[i])*prod(abs(x[l])+abs(y[l])
                            for l in range(d) if l != i) for i in range(d))
                check("independent assignment", abs(delta) <= bound)
                unit_test += delta
                # Neither the joint mask nor the cell factors over the heights.
                cell = ((sum(h) >= 1), (h[0] == h[-1]) ^ bool((p+idx)%2))
                mask = (1 if h[0] <= h[1]+h[2] else -1) * (0 if h[0] == h[1] else 1)
                bins[cell] += mask*delta
                signed[cell] += mask*delta
                mixed += abs(mask*delta)
                total_p += abs(delta)
            cl = sum(abs(v) for v in bins.values())
            grouped += cl
            raw_error += unit_test
            full += total_p
            check("joint mask", cl <= mixed <= total_p)
            caps = [sum(abs(xbins[c][i][jj])+abs(ybins[c][i][jj]) for c in heights)
                    for i,jj in pairs]
            t = sum(prices[pair]*prod(caps[jj] for jj in range(d) if i != jj)
                    for i,pair in enumerate(pairs))
            check("product bound", total_p <= t)
            total += t
        def unsplit(f):
            b = mm(f,mm(raw,transpose(f)))
            return sum(sign*prod(b[i][jj] for i,jj in pairs) for sign,pairs in roster)
        check("uncut restoration", raw_error == unsplit(old)-unsplit(new))
        observed = sum(abs(v) for v in signed.values())
        check("signed grouping", observed <= grouped <= full <= total)
        check("strict grouping", 0 < observed < full)
        weight = (idx+1)*prod(c*c+m*m*(1-c*c) for c,_ in data)
        histories.append((weight,observed,grouped,full,total,rows))

    partition = sum(h[0] for h in histories)
    check("one normalization", partition > 0 and sum(w/partition for w,*_ in histories) == 1)
    av = [sum(h[0]*h[i] for h in histories)/partition for i in range(1,5)]
    check("pre-average variation", 0 < av[0] <= av[1] <= av[2] <= av[3])
    for i in range(12):
        left = sum(h[0]*norm2(h[-1][i][0]) for h in histories)/partition
        right = sum(h[0]*norm2(h[-1][i][1]) for h in histories)/partition
        for q in (0,Q(1,3),Q(1,2),Q(3,5),Q(4,5),1):
            lhs = sum(h[0]*sum(v for c,v in zip(sorted(set(x[0] for x in data)),
                    h[-1][i][-1],strict=True) if c <= q)
                    for data,h in zip(cases,histories,strict=True))/partition
            check("probability window", lhs**2 <= (1-m)**2*q**2*left*right)


if __name__ == "__main__":
    exterior_cases()
    price_cases()
    for category, number in sorted(counts.items()):
        print(category, number)
    print("PASS", sum(counts.values()), "rational checks")
