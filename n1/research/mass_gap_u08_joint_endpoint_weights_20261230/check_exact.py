#!/usr/bin/env python3
"""Independent finite Pfaffians, including all uncut spectator components.

All inequalities use rational upper or lower bounds certified by squaring.
No Wilson sampling or approximation of a physical path measure is involved.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import factorial, isqrt, prod
from pathlib import Path
import runpy

prior = Path(__file__).resolve().parent.parent / "mass_gap_u08_filtered_exterior_rows_20261229" / "check_exact.py"
if sha256(prior.read_bytes()).hexdigest() != "80099a5f9b3f8bd74893fa7a2ea3c295abf41c432523bd088a3d7a984a5e0087":
    raise RuntimeError("earlier rational arithmetic changed")
if not __debug__:
    raise RuntimeError("use Python with assertions")
tools = runpy.run_path(str(prior))
(Z, O, I, eye, mat, tr, adj, mul, pf, row, expand, regulator, check, inv, lin, sub,
 plus, dot, norm2, word, parts, all_blocks, complete, wedge, blockadd, counts) = (
    tools[k] for k in ("Z", "O", "I", "eye", "mat", "tr", "adj", "mul", "pf", "row",
                       "expand", "regulator", "check", "inv", "lin", "sub", "plus",
                       "dot", "norm2", "word", "parts", "all_blocks", "complete",
                       "raise_row", "blockadd", "counts"))
tools["rng"].seed(3051716)
ZERO, ONE = (Q(0), Q(1)), (Q(1), Q(0))
A, B = (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13))


def bounds(q):
    q = Q(q)
    scale = 1 << 50
    a = Q(isqrt(q.numerator * scale**2 // q.denominator), scale)
    b = a if a*a == q else a + Q(1, scale)
    assert a*a <= q <= b*b
    return a, b


def power_set(t):
    for k in range(len(t)+1):
        yield from combinations(t, k)


def add_many(pairs, d):
    v = [O]*d
    for c, a in pairs:
        v = plus(v, a, 1, c)
    return v


def test_draw(spectrum, mass, k, repeated, exhaustive):
    K, J, _, _ = regulator(spectrum, mass)
    H = mul(K, J)
    n = len(H)
    s, t = row(n, 1), row(n, -1)
    lines = [(1, s), (1, s) if repeated else (-1, t)]
    output = expand(lines)
    signs = [c for c, _ in lines]
    d = len(output)
    g = mul(output, H, tr(output))
    xi = word(g)
    N2 = norm2(xi)
    N, Nu = bounds(N2)
    even, odd = complete(xi, signs)
    check("uncut domination", N2 <= (even+odd)**2 and N2 >= 1)
    profile = mul(output, K, adj(output))
    D = sub(K, mul(K, adj(output), inv(lin(eye(d), profile)), output, K))
    KA = mul(D, J)
    # Literal lower-row combinations, no changes of any spectator.
    f = [plus(output[i % d], output[(i+1) % d], Z(1, i % 2), Q(i+1, k))
         for i in range(k)]
    if repeated:
        f[-1] = f[0]
    blocks = all_blocks(spectrum)
    heights = tuple(blocks)
    R2 = max(norm2(v) for v in f)
    entries = {(i, c): u for i, v in enumerate(f)
               for c, u in [(None, v), *parts(v, blocks).items()]}
    cov = mul(list(entries.values()) + output, H, tr(list(entries.values()) + output))
    idx = {q: j for j, q in enumerate(entries)}
    first_output = list(range(len(entries), len(cov)))
    scalar = lambda a, b: cov[idx[a]][idx[b]]
    cols = {q: cov[idx[q]][-d:] for q in idx}
    check("vacuum covariance", g == [r[-d:] for r in cov[-d:]])
    check("ordered skew", all(cov[i][j] == -cov[j][i]
          for i in range(len(cov)) for j in range(len(cov))))
    for (i, c), (j, h) in product(idx, repeat=2):
        if c is None or h is None:
            continue
        a = scalar((i, c), (j, h))
        check("one height per free contraction", c == h or not a)
        check("true height kinetic price", c*c*a.norm2() <=
              norm2(entries[i, c])*norm2(entries[j, h]))

    def direct(r, shift=O):
        ii = [idx[e] for e in r] + first_output
        m = [[cov[a][b] for b in ii] for a in ii]
        if shift:
            j = len(r)-2
            m[j][j+1] -= shift
            m[j+1][j] += shift
        return word(m, len(r))

    x, y = k-2, k-1
    corrections = {}

    @lru_cache(None)
    def rec(r, changed=False):
        if not r:
            return xi
        a, rest = r[0], r[1:]
        # Creation is followed by the exterior ordering sign.
        z = wedge(cols[a], rec(rest, changed))
        if len(rest) % 2:
            z = [-v for v in z]
        for j, b in enumerate(rest):
            u = scalar(a, b)
            if changed:
                u -= corrections.get((a, b), O)
            if u:
                z = plus(z, rec(rest[:j]+rest[j+1:], changed), 1, u*(-1)**j)
        return z

    for i in heights:
        for j in heights:
            a, b = (x, i), (y, j)
            u = rec((a, b))
            c = dot(xi, u)*Q(1, N2)
            corrections[a, b], corrections[b, a] = c, -c
            z = plus(u, xi, 1, -c)
            va, vb = rec((a,)), rec((b,))
            check("intrinsic projection", not dot(xi, z))
            check("two free terminal", norm2(z)*N2 ==
                  norm2(va)*norm2(vb)-dot(va, vb).norm2())
            dressed = mul([entries[a]], KA, tr([entries[b]]))[0][0]
            check("dressed correction", (c-dressed).norm2()*N2**2 <=
                  2*norm2(va)*norm2(vb))
    for i in range(k):
        p = sum((norm2(rec(((i, c),)))/norm2(entries[i, c])
                 for c in heights if norm2(entries[i, c])), Q())
        check("free endpoint budget", mass**2*p*p <= (2*d*odd)**2*N2)
    labels = tuple(range(k))
    grid = list(product(heights, repeat=k))
    absolute, residual = {}, {}
    for h in grid:
        r = tuple(zip(labels, h))
        w = rec(r)
        c = corrections[r[-2], r[-1]]
        reduced = rec(r, True)
        check("scalar removed once", reduced == plus(w, rec(r[:-2]), 1, -c))
        if exhaustive or h[:2] == heights[:2] or len(set(h)) == 1:
            check("direct full Pfaffian", direct(r) == w)
            check("direct modified Pfaffian", direct(r, c) == reduced)
            check("adjacent exchange", rec((r[1], r[0], *r[2:])) == [-v for v in w])
        absolute[h] = bounds(norm2(w))[1]
        residual[h] = bounds(norm2(reduced))[1]

    empty = lambda h: tuple(zip(labels, h))
    actual = add_many(((I, rec(empty(h))) for h in grid), len(xi))
    check("whole original word", actual == direct(empty((None,)*k)))
    if repeated:
        check("repeated uncut endpoint", not any(actual))
    nonlocal_masks(labels, blocks, grid, rec, empty, xi, actual)
    # Certify the induction for three height scales. A is determined
    # from the column and line bounds independently of the tested word.
    spectral = [next(c for c, ids in blocks.items() if i in ids) for i in range(n)]
    q = Q(1, 7)
    for scale in (q, Q(1), Q(1024)):
        cap = lambda c: min(1, c/scale)
        t = q/scale
        D0 = mul(output, H)
        radial = sum(cap(spectral[j])**2 * r[j].norm2() for r in D0 for j in range(n))
        cost = max(R2/scale, bounds(R2*radial)[1])
        growth = max(Q(1), cost/t)
        for i in labels:
            paid = sum((cap(c)*bounds(norm2(cols[i, c]))[1] for c in heights), Q())
            check("paid column by energy", paid <= cost)
        for free in ((), *((i,) for i in labels), (x, y)):
            table = residual if len(free) == 2 else absolute
            val = sum(v*prod(cap(c) for j, c in enumerate(h) if j not in free)
                      for h, v in table.items())
            coeff = factorial(k)*growth**k*t**((k+1-len(free))//2)
            T = 2*d*R2*odd/mass
            limit = (Nu, Nu+bounds(T*Nu)[1], Nu+T)[len(free)]
            check(("all paid", "arbitrary free position", "two free reduced")[len(free)],
                  val <= coeff*limit)
            if len(free) == 1:
                check("single denominator", val*val <= 2*coeff**2*N*(N+T))
        L = lambda h: max((cap(c) for c in h), default=0)
        if k == 2:
            check("plain origin modulus", sum(L(h)*v for h, v in absolute.items())**2
                  <= 8*(factorial(2)*growth**2*t)**2*N*(N+T))
    rec.cache_clear()


def nonlocal_masks(labels, blocks, grid, rec, arrange, xi, actual):
    """Joint, nonsmooth weight. Values on coordinate faces use the same formula."""
    k = len(labels)

    @lru_cache(None)
    def mask(h):
        l = [min(Q(1), 2*c) for c in h]
        return I + sum((Z(1, (-1)**(i+j))*abs(l[i]-l[j]) *
                       prod(1+l[u] for u in labels if u not in (i, j))
                       for i, j in combinations(labels, 2)), O)

    def extend(s, z, zero):
        vals = dict(zip(s, z, strict=True))
        return tuple(vals.get(a, zero) for a in labels)

    result = add_many(((mask(h), rec(arrange(h))) for h in grid), len(xi))
    rebuilt = [O]*len(xi)
    terms = {h: O for h in grid}
    for s in power_set(labels):
        # Fiber grouping directly from all full words. Compare with a
        # second calculation using uncut rows at the forgotten positions.
        store = {}
        for h in grid:
            z = tuple(h[i] for i in s)
            store[z] = plus(store.get(z, [O]*len(xi)), rec(arrange(h)))
        sub = list(power_set(s))
        for z, v in store.items():
            h = extend(s, z, None)
            check("forgotten positions before norm", v == rec(arrange(h)))
            c = sum(((-1)**(len(s)-len(t))*mask(extend(t, (h[a] for a in t), 0))
                     for t in sub), O)
            if len(s) == 1:
                check("one face", c.norm2() <= 2*(k*min(1, 2*z[0]))**2)
            if len(s) > 1:
                w = [min(Q(1), 2*d) for d in z]
                bound = sum(prod(w[:i]+w[i+1:]) for i in range(len(s)))
                check("mixed face", c.norm2() <= 2*(4*k*k*bound)**2)
            if not s:
                check("zero face", c == I and v == actual)
            rebuilt = plus(rebuilt, v, 1, c)
            for a in grid:
                if tuple(a[i] for i in s) == z:
                    terms[a] += c
    check("all anchored cells", all(mask(h) == v for h, v in terms.items()))
    check("joint recovery", rebuilt == result)

def threshold():
    # Bare weight is fixed as y changes. The multiplier is (|c-d|/r)^gamma
    # clipped at one. One calculation covers the whole positive square.
    for x in (2, 4, 16, 49, 256, 1024, 2**17):
        w = Q(1, x)
        s = w**3
        b, t = s*s, s*s*w
        pre = w*w*(1+t*t)*(1+4*t*t)/(4*t**4)
        # Bound the actual difference of overlap heights, divided by t.
        low, high = bounds(1/(1+t*t))
        low2, high2 = bounds(1/(1+4*t*t))
        gap = (2*low2-high, 2*high2-low)
        check("true height gap", Q(1,3) <= gap[0] <= gap[1] <= 2)
        for y in (Q(0), w, w**3, w**9):
            m = b*y
            vac = (t*t+m*m)*(4*t*t+m*m)/((1+t*t)*(1+4*t*t))
            Zm = 1-w*w+pre*vac
            pi = pre*vac/Zm
            check("bare mass sweep", Zm == 1+5*y*y/4+y**4/(4*w*w))

            def block(r):
                return mat(4,4,lambda i,j:
                    Z((-1)**i * ((m if i < 2 else -m) if i//2 == j//2 else r)
                      /(r*r+m*m)) if i%2 != j%2 else O)

            cov = blockadd([block(t), block(2*t), [[O]*4 for _ in range(4)]])
            spec = [[Z(s) if j < 8 and j%4 == i else O for j in range(12)] for i in range(4)]
            f = [z + Z(s*w*(j==4) + s*(j==8)) for j,z in enumerate(spec[0])]
            g = [z + Z(s*w*(j==3) + s*(j==11)) for j,z in enumerate(spec[3])]
            check("six independent", len(tools["reduce_rows"]([f,g]+spec)[1]) == 6)
            basis = {i: list(range(4*i,4*i+4)) for i in range(3)}
            c = {}
            for i, j in product(basis, repeat=2):
                v = [parts(f,basis)[i],parts(g,basis)[j]]+spec
                c[i,j] = pi*pf(mul(v,cov,tr(v)))
                check("unit block", max(i,j) != 2 or not c[i,j])
            a = Q(3,4)/(w*Zm)
            check("diagonal free multiplier", c[0,1] == a and c[1,0] == (1+w)**2*a)
            check("diagonal contribution", c[0,0] == c[1,1] == -(1+w)*a)
            check("uncut shrinks", sum(c.values(),O) == w*w*a)
            S = (c[0,1]+c[1,0]).r
            # Evaluate a lower bound for the square of the signal at exponent 1/2.
            check("continuous sublinear divergence", S*S*gap[0]*w >= 1/(12*w))
            check("critical Lipschitz upper", S*gap[1]*w <= 5)
            check("critical Lipschitz lower", S*gap[0]*w >= Q(1,6))
            for p in (w,w*w,w**5):
                check("physical linear gain", p/6 <= p*S*gap[0]*w <= p*S*gap[1]*w <= 5*p)


def parser():
    parse = runpy.run_path(str(Path(__file__).with_name("verify.py")))["parse"]
    k = "Endpoint.verify"
    first = f"'{k}' depends on axioms: [propext,\n  Classical.choice, Quot.sound]"
    check("multiline axiom report", parse(first, [k], "Only")[k] == ["Classical.choice","Quot.sound","propext"])
    for log, names in (("", [k]), (first, []), (first+"\n"+first, [k]),
                       (first.replace("propext","extra_postulate"), [k]),
                       (first.replace("Quot.sound","propext"),[k]),
                       ("warning\n"+first,[k]), (first+"\nnoise",[k])):
        try:
            parse(log, names, "Only")
        except ValueError:
            check("reject malformed replay", True)
        else:
            raise AssertionError((log,names))


def main():
    parser()
    threshold()
    for cfg in (([A,A,B], Q(1,9), 2, False, True),
                ([ZERO, ONE, A], Q(2,9), 3, True, True),
                (["+", "+", A, B], Q(1,8), 4, False, True),
                (["-", "-", B, B], Q(1,5), 5, False, True),
                ([A,B], Q(1,31), 6, True, True),
                ([A,A,B], Q(2,11), 6, False, True)):
        test_draw(*cfg)
    for tag, n in sorted(counts.items()):
        print(f"{n:5} {tag}")
    print(f"PASS {sum(counts.values())} exact checks in {len(counts)} groups")


if __name__ == "__main__":
    main()
