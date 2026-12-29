#!/usr/bin/env python3
"""Independent finite checks on Gaussian rationals. No sampling of a gauge law."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod
from pathlib import Path
from random import Random
import runpy

rng = Random(3051692)
counts = Counter()


def check(tag, assertion):
    if not assertion:
        raise AssertionError((tag, dict(counts)))
    counts[tag] += 1


class Z:
    __slots__ = ("r", "i")

    def __init__(self, r=0, i=0):
        self.r, self.i = r, i

    def __add__(self, x):
        if isinstance(x, Z):
            return Z(self.r+x.r, self.i+x.i)
        return Z(self.r+x, self.i)

    __radd__ = __add__

    def __neg__(self):
        return Z(-self.r, -self.i)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return x + (-self)

    def __mul__(self, x):
        if isinstance(x, Z):
            return Z(self.r*x.r-self.i*x.i, self.i*x.r+self.r*x.i)
        return Z(self.r*x, self.i*x)

    __rmul__ = __mul__

    def conj(self):
        return Z(self.r, -self.i)

    def norm2(self):
        return self.r**2+self.i**2

    def inv(self):
        return self.conj() * (Q(1)/self.norm2())

    def __bool__(self):
        return bool(self.r or self.i)

    def __eq__(self, x):
        return not (self-x)


O, I = Z(), Z(1)


def mat(m, n, f):
    return [[f(i, j) for j in range(n)] for i in range(m)]


def eye(n):
    return mat(n, n, lambda i, j: I if i == j else O)


def tr(a):
    return [list(v) for v in zip(*a, strict=True)]


def adj(a):
    return [[x.conj() for x in v] for v in tr(a)]


def lin(a, b, t=1, u=1):
    return mat(len(a), len(a[0]), lambda i, j: a[i][j]*t + b[i][j]*u)


def sub(a, b):
    return lin(a, b, 1, -1)


def mul(a, *rest):
    for b in rest:
        assert len(a[0]) == len(b)
        columns = tr(b)
        a = [[sum((x*y for x, y in zip(v, w) if x and y), O)
              for w in columns] for v in a]
    return a


def zero(a):
    return all(not any(v) for v in a)


def reduce_rows(a):
    m, n = len(a), len(a[0])
    b = [v[:] for v in a]
    pivots = []
    for j in range(n):
        k = len(pivots)
        row = next((l for l in range(k, m) if b[l][j]), None)
        if row is None:
            continue
        pivots.append(j)
        b[k], b[row] = b[row], b[k]
        t = b[k][j].inv()
        b[k] = [t*x for x in b[k]]
        for i in range(m):
            if i == k or not b[i][j]:
                continue
            t = b[i][j]
            b[i] = [x-t*y for x, y in zip(b[i], b[k])]
    return b, pivots


def rank(a):
    return len(reduce_rows(a)[1])


def inv(a):
    n = len(a)
    b, piv = reduce_rows([x+y for x, y in zip(a, eye(n))])
    assert piv == list(range(n))
    return [v[n:] for v in b]


def orthogonal_remainder(a):
    piv = reduce_rows(a)[1]
    one = eye(len(a))
    if not piv:
        return one
    x = [[v[j] for j in piv] for v in a]
    return sub(one, mul(x, inv(mul(adj(x), x)), adj(x)))


def pf(a):
    @lru_cache(None)
    def rec(idx):
        if not idx:
            return I
        i = idx[0]
        return sum(((-1)**(j+1) * a[i][idx[j]] * rec(idx[1:j]+idx[j+1:])
                    for j in range(1, len(idx)) if a[i][idx[j]]), O)

    return rec(tuple(range(len(a))))


def sector_pf(a, b):
    """Coefficient of z^i in Pf(z a + b), preserving signs."""
    @lru_cache(None)
    def rec(idx):
        if not idx:
            return [I]
        out = [O]*(len(idx)//2+1)
        i = idx[0]
        for j, l in enumerate(idx[1:], 1):
            for p, y in enumerate(rec(idx[1:j]+idx[j+1:])):
                out[p] += (-1)**(j+1)*y*b[i][l]
                out[p+1] += (-1)**(j+1)*y*a[i][l]
        return out
    return rec(tuple(range(len(a))))


def partner(v):
    return [v[i ^ 1].conj()*(1 if i % 2 else -1) for i in range(len(v))]


def sign(i):
    return 1 if i % 4 < 2 else -1


def row(n, s):
    return [Z(rng.randrange(-2, 3), rng.randrange(-2, 3)) if sign(i) == s else O
            for i in range(n)]


def blockadd(blocks):
    n = len(blocks)*4
    return mat(n, n, lambda i, j: blocks[i//4][i%4][j%4] if i//4 == j//4 else O)


def unitaries(i):
    # Rational quaternion rotations in the cross-Weyl block.
    a = Z(Q(1, 5), Q(2, 5)*(-1)**i)
    b = Z(Q(4, 5)*(-1)**(i//2), Q(2, 5))
    return [[a, b], [-b.conj(), a.conj()]]


def regulator(spectrum, m):
    blocks = []
    vacuum = Q(1)
    for j, pair in enumerate(spectrum):
        if pair in ("+", "-"):
            # A single quaternion kernel of the indicated chirality.
            keep = 1 if pair == "+" else -1
            blocks.append(mat(4, 4, lambda i, l: I if i == l and sign(i) != keep else O))
            vacuum *= m
            continue
        c, s = pair
        assert c*c+s*s == 1
        u = unitaries(j)
        check("unitary", mul(u, adj(u)) == eye(2))
        def entry(i, l):
            if i == l:
                return Z(c*c)
            if i < 2 <= l:
                return u[i][l-2]*(c*s)
            if l < 2 <= i:
                return u[l][i-2].conj()*(-c*s)
            return O
        blocks.append(mat(4, 4, entry))
        vacuum *= c*c + m*m*s*s
    d = blockadd(blocks)
    n = len(d)
    one = eye(n)
    spin = mat(n, n, lambda i, j: Z((-1)**i) if j == (i ^ 1) else O)
    gamma = mat(n, n, lambda i, j: Z(sign(i)) if j == i else O)
    ci = mul(spin, gamma)
    k = mul(sub(one, d), inv(lin(d, one, 1-m, m)))
    check("GW", lin(d, adj(d)) == lin(mul(d, adj(d)), mul(d, adj(d))))
    check("charge", tr(mul(k, ci)) == lin(mul(k, ci), one, -1, 0))
    check("massive mirror", lin(k, adj(k)) == lin(mul(k, adj(k)), one, 2*m, 0))
    return k, ci, gamma, vacuum


def expand(lines):
    return [u for _, v in lines for u in (v, partner(v))]


def evaluate(k, ci, lines, extra=()):
    rows = expand(lines) + list(extra)
    return prod(s for s, _ in lines) * pf(mul(rows, k, ci, tr(rows))) if rows else I


def signed(k, ci, lines):
    value = evaluate(k, ci, lines)
    check("complete positive", value.i == 0 and value.r >= 0)
    return value.r


def conditional(k, ci, gamma, lines, f, g):
    n = len(k)
    u = expand(lines)
    gram = mul(u, k, adj(u))
    weight = signed(k, ci, lines)
    if rank(gram) < len(u):
        check("singular zero", weight == 0)
        check("singular extension", evaluate(k, ci, lines, [f, g]) == 0)
        check("singular four", evaluate(k, ci, lines, [f, partner(f), g, partner(g)]) == 0)
        return None
    check("nonsingular", weight > 0)
    t = sub(k, mul(k, adj(u), inv(gram), u, k))
    check("rank change", rank(sub(k, t)) <= len(u))
    check("right annihilation", zero(mul(t, adj(u))))
    check("left annihilation", zero(mul(u, t)))
    check("conditional symmetry", mul(gamma, t, gamma) == adj(t))
    check("skew", zero(lin(mul(t, ci), tr(mul(t, ci)))))
    for extra in ([f, g], [f, partner(f)], [f, g, partner(f), partner(g)],
                  [f, partner(f), g, partner(g)]):
        check("Schur Pfaffian", evaluate(k, ci, lines, extra) ==
              weight*evaluate(t, ci, [], extra))
    for s, v in ((-1, f), (1, g)):
        check("complete increment", signed(k, ci, lines+[(s, v)]) ==
              weight*signed(t, ci, [(s, v)]))
    z = evaluate(t, ci, [], [f, g])
    y = evaluate(t, ci, [], [f, partner(g)])
    comp = signed(t, ci, [(-1, f), (1, g)])
    check("cross signs", comp == z.norm2()+y.norm2()+
          signed(t, ci, [(-1, f)])*signed(t, ci, [(1, g)]))
    check("partner", evaluate(t, ci, [], [partner(f), partner(g)]) == z.conj())
    return t

def projected(k, ci, t, spectrum, m, h):
    n = len(k)
    dim = n//2 + 1
    f = [row(n, -1) for _ in range(dim)]
    g = [row(n, 1) for _ in range(dim)]
    x, y = mul(f, sub(k, t)), mul(g, sub(k, t))
    p, q = orthogonal_remainder(x), orthogonal_remainder(y)
    i0 = eye(dim)
    for a, b in ((p, x), (q, y)):
        check("output budget", rank(sub(i0, a)) == rank(b) <= h)
        check("entry bound", max(c.norm2() for v in a for c in v) <= 1)
        check("orthogonal", adj(a) == a == mul(a, a))
        check("no correction", zero(mul(a, b)))
    pfrows, pgrows = mul(p, f), mul(q, g)
    z = mul(f, t, ci, tr(g))
    for lower, upper in ((Q(1, 4), Q(3, 5)), (Q(5, 13), Q(4, 5)), (Q(2, 5), 1)):
        heights = [c for c, _ in spectrum for _ in range(4)]
        e = mat(n, n, lambda i, j: I if i == j and lower <= heights[i] < upper else O)
        soft = mat(n, n, lambda i, j: I if i == j and heights[i] < lower else O)
        raw = mul(pfrows, e, k, ci, tr(pgrows))
        w = lin(lin(mul(sub(i0, p), z), mul(p, z, tr(sub(i0, q)))), raw)
        check("approx rank", rank(w) <= 2*h + rank(e))
        check("tail identity", sub(z, w) == mul(pfrows, sub(eye(n), e), k, ci, tr(pgrows)))
        check("regular contribution", rank(raw) <= rank(e))
        below = mul(pfrows, soft, k, ci, tr(pgrows))
        fn = [sum(v.norm2() for v in a) for a in mul(pfrows, t)]
        gn = [sum(v.norm2() for v in a) for a in mul(pgrows, t)]
        for i, j in ((i, j) for i in range(dim) for j in range(dim)):
            check("inner bound", below[i][j].norm2() <= 4*lower*lower*fn[i]*gn[j])
    check("mass sign", lin(t, adj(t)) == lin(mul(t, adj(t)), eye(n), 2*m, 0))


def split_checks(k, ci):
    n = len(k)
    for degree in range(1, 6):
        for mask in (set(), {0}, {0, 2}, set(range(n//4))):
            e = mat(n, n, lambda i, j: I if i == j and i//4 in mask else O)
            r = [row(n, (-1)**i) for i in range(2*degree)]
            a = mul(r, e, k, ci, tr(r))
            b = mul(r, sub(eye(n), e), k, ci, tr(r))
            groups = sector_pf(a, b)
            for z, w in ((1, 1), (2, -3), (Z(Q(3, 5), Q(4, 5)), Z(0, 1))):
                value = sum((y * prod([z]*i) * prod([w]*(degree-i))
                             for i, y in enumerate(groups)), O)
                check("channel grouping", value == pf(lin(a, b, z, w)))
            ra, rb = rank(a), rank(b)
            for i, c in enumerate(groups):
                check("both ranks", not c or (2*i <= ra and 2*(degree-i) <= rb))
    # Rank two need not kill any particular matching on four slots.
    v = [[Z(1), Z(i)] for i in range(4)]
    a = mul(v, [[O, I], [-I, O]], tr(v))
    check("cancellation", not pf(a) and all(a[i][j] for i, j in combinations(range(4), 2)))


def derivative(values):
    # Evaluate the polynomial and its derivative at zero by Lagrange
    # interpolation at 1/d, ..., (d-1)/d. Check one extra node.
    d = len(values)+1
    x = [Q(i, d) for i in range(1, d)]
    at0, d0, last = Q(0), Q(0), Q(0)
    for i, y in enumerate(values[:-1]):
        others = [j for j in range(len(values)-1) if i != j]
        denom = prod(x[i]-x[j] for j in others)
        term = y*prod(-x[j] for j in others)/denom
        at0 += term
        d0 -= term*sum(1/x[j] for j in others)
        last += y*prod(x[-1]-x[j] for j in others)/denom
    check("degree", last == values[-1])
    return at0, d0


def mass_sources():
    for spectrum in ([A, B], ["+", "+"], ["-", "-"], [ZERO, A]):
        n = 4*len(spectrum)
        basis = eye(n)
        selected = [(sign(i), basis[i]) for i in range(0, n, 2)]
        sets = [list(a) for length in (1, 3) for a in combinations(selected, length)]
        sets += [[(s, row(n, s)) for s in signs] for signs in ((1,), (-1, 1, 1))]
        vals = [[] for _ in sets]
        extra = [[[] for _ in selected] for _ in sets]
        for i in range(1, n//2+3):
            m = Q(i, n//2+3)
            k, ci, _, vacuum = regulator(spectrum, m)
            for l, lines in enumerate(sets):
                vals[l].append(vacuum*signed(k, ci, lines))
                for j, e in enumerate(selected):
                    extra[l][j].append(vacuum*signed(k, ci, lines+[e]))
        for v, mark in zip(vals, extra):
            at0, d0 = derivative(v)
            check("odd at zero", at0 == 0)
            check("single derivative", d0 == sum(derivative(y)[0] for y in mark))
    # Non-uniform integrability on an allowed algebraic index stratum.
    for m in (Q(1, 10), Q(1, 100), Q(1, 1000)):
        k, ci, _, vac = regulator(["+", "+"], m)
        weight = signed(k, ci, [(1, eye(8)[i]) for i in (0, 4)])
        check("saturated sector", weight == 1/(m*m) and vac*weight == 1)


def signs():
    def rnd():
        return Z(Q(rng.randrange(-9, 10), 5), Q(rng.randrange(-9, 10), 7))
    for _ in range(100):
        mu, err, cross, word = [rnd() for _ in range(4)]
        a = Q(rng.randrange(6), 3)
        tau = a*mu+err
        joint = a*word+mu*err.conj()+err*mu.conj()+cross
        check("uncrossed cancellation",
              joint.r-2*(tau*mu.conj()).r+a*mu.norm2() == a*(word.r-mu.norm2())+cross.r)


def parser():
    parse = runpy.run_path(str(Path(__file__).resolve().with_name("verify.py")))["parse"]
    name = "VacuumRank.test"
    first = f"'{name}' depends on axioms: [propext,\n  Classical.choice, Quot.sound]"
    check("valid log", len(parse(first, [name])) == 1)
    for bad in ("", first+("\n"+first), first.replace("propext", "sorryAx"),
                first.replace("propext", "Quot.sound"), first.replace(name, "Other."+name),
                "warning: stale proof\n"+first, first+"\nerror: unclosed goal"):
        try:
            parse(bad, [name])
        except ValueError:
            check("rejected log", True)
        else:
            raise AssertionError(bad)


A, B, D = (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13)), (Q(8, 17), Q(15, 17))
ZERO, ONE = (0, 1), (1, 0)


def main():
    for spectrum in ([ZERO, B, A, A], [ONE, B, D, A], ["+", "+", D, B], ["-", "-", B, B]):
        n = 4*len(spectrum)
        for m in (Q(1, 41), Q(2, 5)):
            k, ci, gamma, _ = regulator(spectrum, m)
            v, w = row(n, 1), row(n, -1)
            for lines in ([(1, v), (-1, w)], [(1, v), (1, v)],
                          [(1, v), (1, row(n, 1))], [(1, eye(n)[0]), (-1, eye(n)[2])], [(-1, w)]):
                t = conditional(k, ci, gamma, lines, row(n, -1), row(n, 1))
                if t and len(lines) == 2 and lines[0][1] is v and lines[1][1] is w and \
                        all(isinstance(pair, tuple) for pair in spectrum):
                    projected(k, ci, t, spectrum, m, len(expand(lines)))
            if spectrum[0] == ZERO:
                split_checks(k, ci)
    mass_sources()
    signs()
    parser()
    for tag, num in sorted(counts.items()):
        print(f"{num:5} {tag}")
    print(f"PASS {sum(counts.values())} exact checks in {len(counts)} groups")


if __name__ == "__main__":
    main()
