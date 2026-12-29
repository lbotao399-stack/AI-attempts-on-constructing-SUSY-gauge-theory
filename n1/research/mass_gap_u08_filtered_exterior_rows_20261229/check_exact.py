#!/usr/bin/env python3
"""Exact finite checks over Gaussian rationals. No simulation of the gauge law.

Matrix and quartet routines adapted from our #1706 checks (e55f04332).
All helpers are local. Only the Python standard library is required."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
from pathlib import Path
from random import Random
import runpy

rng = Random(3051706)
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


def inv(a):
    n = len(a)
    b, piv = reduce_rows([x+y for x, y in zip(a, eye(n))])
    assert piv == list(range(n))
    return [v[n:] for v in b]


def pf(a):
    @lru_cache(None)
    def rec(idx):
        if not idx:
            return I
        i = idx[0]
        return sum(((-1)**(j+1) * a[i][idx[j]] * rec(idx[1:j]+idx[j+1:])
                    for j in range(1, len(idx)) if a[i][idx[j]]), O)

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


def norm2(v):
    return sum(t.norm2() for t in v)


def dot(v, w):
    return sum((s.conj()*t for s, t in zip(v, w, strict=True) if s and t), O)


def plus(v, w, a=1, b=1):
    return [s*a+t*b for s, t in zip(v, w, strict=True)]


def minor(a, slots):
    return [[a[i][j] for j in slots] for i in slots]


def slots(mask, size):
    return [i for i in range(size) if (mask >> i) & 1]


def word(a, extra=0):
    d = len(a)-extra
    first = list(range(extra))
    out = [O]*(1 << d)
    for mask in range(1 << d):
        if (mask.bit_count()+extra) % 2 == 0:
            out[mask] = pf(minor(a, first + [extra+i for i in slots(mask, d)]))
    return out


def raise_row(u, xi):
    out = [O]*len(xi)
    for i, x in enumerate(u):
        if not x:
            continue
        bit = 1 << i
        for m, z in enumerate(xi):
            if z and not (m & bit):
                a = -1 if (m & (bit-1)).bit_count() % 2 else 1
                out[m | bit] += x*z*a
    return out


def lower(i, xi):
    out = [O]*len(xi)
    bit = 1 << i
    for m, z in enumerate(xi):
        if z and (m & bit):
            a = -1 if (m & (bit-1)).bit_count() % 2 else 1
            out[m ^ bit] = a*z
    return out


def charge(v, signs, residue):
    ans = []
    for m, z in enumerate(v):
        ch = sum(signs[i//2] for i in slots(m, 2*len(signs)))
        ans.append(z if ch % 4 == residue else O)
    return ans


def complete(xi, signs):
    f = [Q(0), Q(0)]
    for mask in range(1 << len(signs)):
        ind = slots(mask, len(signs))
        code = sum(3 << (2*i) for i in ind)
        h = xi[code] * prod(signs[i] for i in ind)
        check("complete sign", h.i == 0 and h.r >= 0)
        f[len(ind) % 2] += h.r
    return f


def all_blocks(spectrum):
    label = []
    for pair in spectrum:
        if pair in ("+", "-"):
            s = 1 if pair == "+" else -1
            label.extend([0 if sign(i) == s else 1 for i in range(4)])
        else:
            label.extend([pair[0]]*4)
    return {c: [i for i, x in enumerate(label) if x == c] for c in sorted(set(label))}


def parts(v, blocks):
    return {a: [z if i in ind else O for i, z in enumerate(v)]
            for a, ind in blocks.items()}


def row_product(a, u):
    return tr(mul(a, tr([u])))[0]


def scalar(k, f, g):
    return mul([f], k, tr([g]))[0][0]


def test_endpoints(m, lines, k, ci, spectrum):
    b = expand(lines)
    d = len(b)
    signs = [s for s, _ in lines]
    blocks = all_blocks(spectrum)
    skew = mul(k, ci)
    h, c = mul(b, k, adj(b)), mul(b, skew)
    a = mul(c, tr(b))
    j = mat(d, d, lambda i, j: Z(signs[i//2]*(-1)**i) if j == (i ^ 1) else O)
    check("retained charge conversion", mul(h, j) == a)
    check("retained real part", lin(h, adj(h)) == lin(mul(c, adj(c)), eye(d), 2*m, 0))
    check("retained skew", zero(lin(a, tr(a))))
    xi = word(a)
    n2 = norm2(xi)
    even, odd = complete(xi, signs)
    xe, xo = charge(xi, signs, 0), charge(xi, signs, 2)
    check("charge split", plus(xe, xo) == xi)
    check("even budget", norm2(xe) <= even**2)
    check("odd budget", norm2(xo) <= odd**2)
    check("vacuum retained", 1 <= n2 <= (even+odd)**2)
    V = tr([raise_row(t, xi) for t in eye(d)])
    VH = mul(V, h)
    for i in range(d):
        check("ground state relation", lower(i, xi) == raise_row(a[i], xi))
        check("dual contraction", tr(VH)[i] ==
              [z*((-1)**(i+1)*signs[i//2]) for z in lower(i ^ 1, xi)])
    one = mul(V, c)
    en = sum(norm2(r) for r in one)
    cross = sum((dot(v, w) for v, w in zip(V, VH, strict=True)), O).r
    check("exact trace", m*en == cross)
    check("trace interference", m*en <= 2*d*even*odd)
    check("divided trace", (m*en)**2 <= (2*d*odd)**2*n2)
    # Anomalous bilinear form, checked against direct exterior projection.
    coeff = [[z.conj() for z in r] for r in mul(inv(lin(eye(d), mul(a, adj(a)))), a)]
    kernel = mul(tr(c), coeff, c)
    check("parallel Hilbert Schmidt", m*m*sum(norm2(r) for r in kernel) <= d*d)
    f0 = plus(b[0], b[-1], 1, Z(0, 1))
    g0 = plus(b[1], b[-2], 2, -1)
    # Independent first and last rows, with repeated labels allowed.
    for f, g in ((f0, g0), (row(len(k), 1), row(len(k), -1))):
        first, last = parts(f, blocks), parts(g, blocks)
        one_sq = Q(0)
        double_sq = Q(0)
        residual_sq = Q(0)
        for i, fi in first.items():
            u = [-z for z in row_product(c, fi)]
            wu = raise_row(u, xi)
            check("one endpoint direct Pf", wu == word(mul([fi]+b, skew, tr([fi]+b)), 1))
            a2 = norm2(fi)
            if a2:
                one_sq += norm2(wu)/a2
            for j, gj in last.items():
                v = row_product(c, gj)
                wv = raise_row(v, xi)
                z = raise_row(u, wv)
                direct = scalar(skew, fi, gj)
                check("direct diagonal", i == j or not direct)
                check("direct price", direct.norm2()*m*m <= a2*norm2(gj))
                actual = plus(z, xi, 1, direct)
                both = [fi, gj]+b
                check("two endpoints direct Pf", actual == word(mul(both, skew, tr(both)), 2))
                alpha = dot(xi, z)*Q(1, n2)
                check("parallel coefficient", alpha == scalar(coeff, u, v))
                rem = plus(z, xi, 1, -alpha)
                check("orthogonal exact", not dot(xi, rem))
                check("relative Wick determinant", norm2(rem)*n2 ==
                      norm2(wu)*norm2(wv)-dot(wu, wv).norm2())
                b2 = a2*norm2(gj)
                if b2:
                    double_sq += norm2(charge(z, signs, 2))/b2
                    residual_sq += norm2(rem)/b2
        check("one endpoint Bessel", one_sq <= en)
        check("odd two endpoints Bessel", m*m*double_sq <= (3*d*odd)**2)
        check("orthogonal Bessel", m*m*residual_sq <= (2*d*odd)**2)


def six_cases():
    # Fix the bare law before varying y = m / b. At zero mass
    # the rare field has probability w^2, and the complementary D=1
    # field has unscaled vacuum one and identically zero centered slots.
    for x in (2, 3, 4, 9, 16, 32, 256, 65536):
        w = Q(1, x)
        s = w**3
        b = s*s
        t = b*w
        p0 = t*t/(1+t*t) * (4*t*t)/(1+4*t*t)
        pre = w*w/p0
        for y in (Q(0), w, w**2, w**4, w**6, w**31):
            m = b*y
            p = (t*t+m*m)/(1+t*t) * (4*t*t+m*m)/(1+4*t*t)
            Zm = 1-w*w+pre*p
            pi = pre*p/Zm
            check("compensated scalar", Zm == 1+5*y*y/4+y**4/(4*w*w))
            check("probability", 0 <= pi <= 1 and 1 <= Zm <= 3)
            js = [[O, I], [-I, O]]
            def block(h):
                u = h*h+m*m
                a, z = m/u, h/u
                return mat(4, 4, lambda i, j: js[i%2][j%2] *
                           ((a if i < 2 else -a) if i//2 == j//2 else z))
            cov = blockadd([block(t), block(2*t)])
            slots0 = eye(8)
            obs = [plus(slots0[i], slots0[i+4], s, s) for i in range(4)]
            a, z = mul(obs, cov, tr(obs))[0][1::2]
            check("same Weyl coefficient", a == y/(w*w+y*y)+y/(4*w*w+y*y))
            check("opposite coefficient", z == w/(w*w+y*y)+2*w/(4*w*w+y*y))
            check("first derivative", pre*p*(2*a) == 5*y/2+y**3/(w*w))
            check("normalized odd", 0 <= 2*pi*a.r <= 4*y)
            check("normalized even", 0 <= pi*(a.norm2()+z.norm2()) <= 4)
            check("normalized inverse", pi*(Q(1)/(w*w+y*y)+Q(1)/(4*w*w+y*y)) <= 2)
            check("even integral", pre*p*(a.norm2()+z.norm2()) == Q(9, 4)+y*y/(w*w))
            both = [obs[0], obs[3]]+obs
            check("uncut repetition", not pf(mul(both, cov, tr(both))))
            fs = [[r*s for r in slots0[i]] for i in (0, 4)]
            gs = [[r*s for r in slots0[i]] for i in (3, 7)]
            values = mat(2, 2, lambda i, j:
                         pf(mul([fs[i], gs[j]]+obs, cov, tr([fs[i], gs[j]]+obs))))
            check("two label cancellation", values[0][0] == values[1][1] ==
                  -values[0][1] == -values[1][0])
            check("six direct", pre*p*values[0][1] == 3/(4*w))
            check("cell lower bound", pi*values[0][1].r >= 1/(4*w))

            # Eight linearly independent retained coordinates. The
            # low restrictions alone have full rank. The last block
            # at height one makes the full Gram uniformly conditioned.
            big = blockadd([block(t), block(2*t), lin(eye(4), eye(4), 0, 0)])
            root = [v + [O]*4 for v in obs]
            extra = []
            for i, v in enumerate(root):
                j = i+4 if i < 2 else i
                extra.append([z+s*(w*(k == j)+(k == i+8)) for k, z in enumerate(v)])
            full = root+extra
            check("independent low restrictions",
                  len(reduce_rows([v[:8] for v in full])[1]) == 8)
            check("independent full rows", len(reduce_rows(full)[1]) == 8)
            scale = mul(full, adj(full))
            # The two-by-two Gram for a fixed spin has determinant b²(2+w²).
            check("uniform Gram", scale[0][0]*scale[4][4]-scale[0][4]*scale[4][0]
                  == b*b*(2+w*w))
            state = word(mul(full, big, tr(full)))
            ev, od = complete(state, [1, -1, 1, -1])
            check("independent odd", pi*od <= 64*y)
            check("independent even", pi*ev <= 256)
            f, g = extra[0], extra[3]
            independent = [f, g] + root
            actual = pf(mul(independent, big, tr(independent)))
            h1 = [f[i] if i < 4 else O for i in range(12)]
            h2 = [g[i] if 4 <= i < 8 else O for i in range(12)]
            resolved = [h1, h2] + root
            check("independent same cell", pf(mul(resolved, big, tr(resolved))) == values[0][1])
            check("independent uncut", actual == w*w*values[1][0])
            check("independent normalized uncut", pre*p*actual == 3*w/4)


def parser():
    parse = runpy.run_path(str(Path(__file__).resolve().with_name("verify.py")))["parse"]
    name = "ExteriorRead.test"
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
    six_cases()
    parser()
    for spectrum in ([ZERO, B, A, A], [ONE, B, D, A], ["+", "+", D, B], ["-", "-", B, B]):
        n = 4*len(spectrum)
        for m in (Q(1, 41), Q(2, 5)):
            k, ci, gamma, _ = regulator(spectrum, m)
            v, w = row(n, 1), row(n, -1)
            for lines in ([(1, v), (-1, w)], [(1, v), (1, v)],
                          [(1, v), (1, row(n, 1)), (-1, w)],
                          [(1, eye(n)[0]), (-1, eye(n)[2])], [(-1, w)]):
                test_endpoints(m, lines, k, ci, spectrum)
    for tag, num in sorted(counts.items()):
        print(f"{num:5} {tag}")
    print(f"PASS {sum(counts.values())} exact checks in {len(counts)} groups")


if __name__ == "__main__":
    main()
