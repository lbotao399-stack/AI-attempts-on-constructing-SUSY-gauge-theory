#!/usr/bin/env python3
"""Exact field tests for the two trace prices. No sampling of a gauge law."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("use ordinary Python with assertions")
path = (Path(__file__).resolve().parent.parent /
        "mass_gap_u07_conditioned_observer_20261229" / "check_exact.py")
if sha256(path.read_bytes()).hexdigest() != "d64b90e2d1f657376dc86ea77ebbc22ed77b178e857e2aebebcefdbe99a69da9":
    raise RuntimeError("the rational matrix test fixture changed")
d = runpy.run_path(str(path))
v = d["v"]
(actual, native, hs2, upper, lower, scale) = (d[q] for q in (
    "actual", "native", "hs2", "upper", "lower", "scale"))
(Z, O, I, eye, mat, tr, adj, lin, mul, sub, zero, rank, inv, row, expand,
 signed, check, partner, ev, rem, counts) = (v[q] for q in (
     "Z", "O", "I", "eye", "mat", "tr", "adj", "lin", "mul", "sub", "zero",
     "rank", "inv", "row", "expand", "signed", "check", "partner", "evaluate",
     "orthogonal_remainder", "counts"))
v["rng"].seed(3051839)


def trace(a):
    return sum((w[i] for i, w in enumerate(a)), O)


def diagonal(entries):
    n = len(entries)
    return mat(n, n, lambda i, j: Z(entries[i]) if i == j else O)


def physical(k, j, t, lines, f, g, a):
    """Original upper-triangle Pfaffians including the old tag, even on four probes."""
    old = signed(k, j, lines)
    m = 1-a*a
    size = len(f)
    inds = range(size)
    F = scale(f, a)
    G = scale(adj(mul(j, tr(g))), a)
    check("conjugate positive row", G == scale([partner(w) for w in g], -a))
    ft, gt = mul(F, t), mul(G, t)
    z = mul(ft, adj(G))
    x = scale(mul(ft, adj(ft)), -m)
    y = mul(ft, j, tr(scale([partner(w) for w in g], a)))
    w = tr(scale(mul(gt, adj(gt)), m))
    price, total = Q(0), O
    for i, l in product(inds, repeat=2):
        fi, gi, fl, gl = f[i], g[i], f[l], g[l]
        p, q = -x[i][i], w[l][l]
        check("signed p", p*old == a*a*signed(k, j, lines+[(-1, fi)]))
        check("signed q", q*old == a*a*signed(k, j, lines+[(1, gl)]))
        check("X on negative rows", x[i][l]*old == a*a*ev(k, j, lines, [fi, partner(fl)]))
        check("V on positive rows", w[i][l]*old == a*a*ev(k, j, lines, [gi, partner(gl)]))
        check("Z mixed", z[i][l]*old == a*a*ev(k, j, lines, [fi, gl]))
        check("Y partner", y[i][l]*old == a*a*ev(k, j, lines, [fi, partner(gl)]))
        pp = a**4*signed(k, j, lines+[(-1, fi), (1, gl)])
        ww = a**4*ev(k, j, lines, [fi, gi, partner(fl), partner(gl)])
        check("four signed", pp == old*(p*q+z[i][l].norm2()+y[i][l].norm2()))
        check("four interlaced", ww == old*(
            z[i][i]*z[l][l].conj()-x[i][l]*w[i][l]+y[i][l]*y[l][i].conj()))
        if w[i][l].i and x[i][l]:
            check("untransposed is wrong", ww != old*(
                z[i][i]*z[l][l].conj()-x[i][l]*w[l][i]+y[i][l]*y[l][i].conj()))
        price += pp
        total += ww
    check("real interlaced sum", not total.i)
    b = m*m*hs2(ft)*hs2(gt)+hs2(z)+hs2(y)
    s = trace(z)
    check("same complete price", b*old == price)
    check("variance", abs(s.norm2()*old-total.r) <= price)
    return F, G, b, s, total.r/old


def slices(d0, k, spectrum, u, vhi):
    heights = native(spectrum)
    n = len(k)
    low = diagonal([int(c < u) for c in heights])
    mid = diagonal([int(u <= c < vhi) for c in heights])
    high = diagonal([int(c >= vhi) for c in heights])
    r = diagonal([Q(1)/(1-c*c) if c < u else Q(0) for c in heights])
    x0 = scale(mul(r, d0, sub(eye(n), adj(d0))), -1)
    check("whole endpoints", lin(low, lin(mid, high)) == eye(n))
    check("circle low factor", mul(k, x0, adj(k)) == scale(mul(low, sub(k, adj(k))), Q(1, 2)))
    check("low exact norm", mul(x0, adj(x0)) == sub(r, low))
    check("twice u", all(a[i].r <= 4*u*u for i, a in enumerate(sub(r, low))))
    kk = mul(k, adj(k))
    check("high operator", all(vhi**2*kk[i][i].r <= 1
                               for i, c in enumerate(heights) if c >= vhi))
    return low, mid, high, x0


def cost(d0, k, t, spectrum, h, a, readings, u, vhi):
    f, g, b, s, _ = readings
    m = 1-a*a
    low, mid, high, x0 = slices(d0, k, spectrum, u, vhi)
    n, size = len(k), len(f)
    correction, one = sub(k, t), eye(size)
    check("rank h", rank(correction) <= h)
    x, y = mul(f, correction), mul(g, correction)
    ft, gt = mul(f, t), mul(g, t)
    z = mul(ft, adj(g))
    ell = mul(f, low, k, adj(g))
    field = mul(f, mid, k, adj(g))
    tail = mul(f, high, k, adj(g))
    check("chiral low factor", ell == mul(f, k, x0, adj(mul(g, k))))
    check("central rank", rank(field) <= rank(mid))
    # No commutation between these comparison errors and D is imposed.
    a0 = scale(f, Q(5, 7))
    b0 = sub(g, scale(list(reversed(g)), Q(1, 4)))
    d1 = hs2(ft)+hs2(gt)
    da, db = sub(f, a0), sub(g, b0)
    price = (upper(hs2(a0)*hs2(b0))/vhi + upper(hs2(mul(da, k))*hs2(g))
             + upper(hs2(a0)*hs2(mul(db, adj(k)))))
    check("right error", hs2(mul(db, adj(k))) == hs2(mul(db, k)))
    if h and not zero(x) and not zero(y) and not zero(mul(rem(x), y)):
        check("discarding one side costs", rank(mul(rem(x), y)) > 0)
    for cols in (0, 1, size-1, size):
        w = mul(field, diagonal([int(i < cols) for i in range(size)]))
        r = rank(w)
        # Genuinely approximate examples. A rational upper bound on the
        # trace norm of the residual is the sum of its column norms.
        err = sub(field, w)
        err1 = sum(upper(hs2([col])) for col in tr(err))
        amplitude = max(2*err1, lower(s.norm2()), Q(1, 31))
        mu = Z(Q(3, 5), Q(4, 5))*amplitude
        p = rem([i+j+l for i, j, l in zip(x, y, w, strict=True)])
        lost = sub(one, p)
        check("joint complement", adj(p) == p == mul(p, p))
        check("two deletions", zero(mul(p, x)) and zero(mul(p, y)) and zero(mul(p, w)))
        check("budget", hs2(lost) == rank(lost) <= 2*h+r)
        check("projected residual", 4*trace(mul(p, err)).norm2() <= mu.norm2())
        e0, e1, e2, e3 = (trace(mul(c, z0)) for c, z0 in
                           ((lost, z), (p, ell), (p, err), (p, tail)))
        check("split at original heights", s == e0+e1+e2+e3)
        check("factor with both rows", e1 == trace(mul(p, ft, x0, adj(mul(p, gt)))))
        check("lost trace", e0.norm2() <= (2*h+r)*b)
        check("product price", m*m*e1.norm2() <= 4*u*u*b)
        check("sum price", e1.norm2() <= u*u*d1*d1)
        check("high transfer", e3.norm2() <= price*price)
        right = (s-mu).norm2()+(2*h+r)*b+amplitude*price
        check("quadratic price", mu.norm2()/16 <= right+(2*u/m)**2*b)
        check("linear price", mu.norm2()/16 <= right+amplitude*u*d1)
        if rank(p) and e1 and h and r and err1:
            check("nondegenerate projection", e1.norm2() > 0)
        if h and p != rem([i+l for i, l in zip(x, w, strict=True)]) and e1:
            check("second side used", rank(p) < size)
    dm = lin(d0, eye(n), 1-m, m)
    for r0 in (da, db):
        e = mul(r0, mid)
        supp = mul(r0, k, dm, mid)
        check("inverse reconstruction", e == lin(supp, mul(e, d0, mid)))
        bound = (m+2*vhi)**2
        check("inverse estimate", hs2(e) <= bound*hs2(mul(r0, k)))


def draws():
    small = (Q(7, 25), Q(24, 25))
    edge = (Q(5, 13), Q(12, 13))
    end = (Q(8, 17), Q(15, 17))
    zero0, one = (Q(0), Q(1)), (Q(1), Q(0))
    for spec, a in (([small, edge, end], Q(3, 4)),
                    (["+", "-", edge, small], Q(255, 256)),
                    ([zero0, one, edge], Q(9, 10)),
                    ([edge, edge, end], Q(13, 17))):
        m = 1-a*a
        d0, k, j = actual(spec, m)
        n = len(k)
        minus = (-1, row(n, -1))
        plus = (1, row(n, 1))
        f = [row(n, -1) for _ in range(6)]
        g = [row(n, 1) for _ in range(6)]
        sums = [[Q(0), O, Q(0), Q(0), Q(0)] for _ in range(2)]
        mu = Z(Q(7, 13), Q(-13, 31))
        for lines in ([], [minus], [plus], [plus, minus], [plus, plus]):
            old, rows = signed(k, j, lines), expand(lines)
            h = len(rows)
            if not old:
                check("zero old", rank(mul(rows, k, adj(rows))) < h)
                check("zero extension", not ev(k, j, lines, [f[0], g[0], partner(f[1]), partner(g[1])]))
                continue
            t = k if not h else sub(k, mul(k, adj(rows), inv(mul(rows, k, adj(rows))), rows, k))
            rd = physical(k, j, t, lines, f, g, a)
            _, _, b, s, w = rd
            parity = len(lines) % 2
            # A fixed positive odd rescaling need not make a probability.
            price = old*(Q(23, 5) if parity else Q(1))
            moments = (1, s, b, w, (s-mu).norm2())
            for i, val in enumerate(moments):
                sums[parity][i] += price*val
            for u in (Q(0), edge[0], end[0]):
                cost(d0, k, t, spec, h, a, rd, u, end[0])
        for total, ss, bb, ww, var in sums:
            check("tagged variance", var <= ww-2*(mu.conj()*ss).r+total*mu.norm2()+bb)



def visible():
    """Nonconstant singular values at tied heights, exact best errors on both sides."""
    lo = (Q(7, 25), Q(24, 25))
    u, vhi = Q(5, 13), Q(8, 17)
    spec = [lo, (u, Q(12, 13)), (u, Q(12, 13)), (vhi, Q(15, 17))]
    n = 4*len(spec)
    for m in (Q(3, 16), Q(7, 255)):
        d0, k, _ = actual(spec, m)
        _, e, _, _ = slices(d0, k, spec, u, vhi)
        # One coefficient per quartet and chirality, repeated on the partner pair.
        neg = [i for i in range(n) if v["sign"](i) < 0]
        pos = [i for i in range(n) if v["sign"](i) > 0]
        size = len(neg)
        c = Q(5, 4)
        for swap, dead in product((0, 1), (0, 1)):
            al, be = [Q(9), Q(7, 13), Q(1, 9), Q(1)], [Q(5), Q(2, 11), Q(3*dead, 5), Q(4)]
            if swap:
                al, be = be, al
            w = diagonal([(al if i in neg else be)[i//4] for i in range(n)])
            left, right = (scale([eye(n)[i] for i in cols], c) for cols in (neg, pos))
            f, g = mul(left, w), mul(right, w)
            fe, ge = mul(f, e), mul(g, e)
            mid = mul(fe, k, adj(ge))
            z = max((mul(w, e)[i][i].r for i in range(n)))
            check("coefficient isometries", mul(left, adj(left)) == mul(right, adj(right)) ==
                  scale(eye(size), c*c))
            check("true upper attained", z == max(al[1:3]+be[1:3]))
            # Off-diagonal block at height u has a unitary factor.
            kval = u*Q(12, 13)/(u*u + (m*Q(12, 13))**2)
            singular = [c*c*al[i//4]*be[i//4]*kval*e[i][i].r for i in neg]
            check("exact singular spectrum", mul(mid, adj(mid)) == diagonal([x*x for x in singular]))
            check("unitary second side", mul(adj(mid), mid) == mul(mid, adj(mid)))
            check("two-sided projection", mul(f, e, k, adj(g)) == mid)
            for r in range(rank(mid)):
                best = sum(sorted(singular, reverse=True)[r:], Q(0))
                for factor in (Q(1, 8), Q(31, 32), Q(1), Q(9, 5), Q(24)):
                    radius = best*factor
                    lam = radius*u/(size*c*c*z)
                    for sign, a, b in ((-1, fe, ge), (1, ge, fe)):
                        a2 = mul(adj(a), a)
                        keep = diagonal([int(a2[i][i].r > (c*lam)**2) for i in range(n)])
                        check("inside E", mul(e, keep) == keep == mul(keep, keep))
                        check("one chirality", mul(diagonal([v["sign"](i) for i in range(n)]),
                                                   keep) == scale(keep, sign))
                        check("least reading", all(w[i][i].r >= lam for i in range(n)
                                                   if keep[i][i]))
                        aa = mul(a, keep)
                        guess = mul(aa, k, adj(b)) if sign < 0 else mul(b, k, adj(aa))
                        check("factor rank", rank(guess) <= rank(keep))
                        err = sub(mid, guess)
                        vals = mul(err, adj(err))
                        check("complement operator", all(x[i].r <= (c*lam)**2 for i, x in
                                                       enumerate(mul(sub(a, aa), adj(sub(a, aa))))))
                        check("trace approximation", all(x[i].r*size**2 <= radius**2
                                                          for i, x in enumerate(vals)))
                        if best > radius:
                            check("both signs seen", rank(keep) > r)
                            check("stable floor", hs2(mul(w, e)) > r*lam**2)
                        if rank(keep) <= r:
                            check("converse including equality", best <= radius)


def powers():
    """Exponents are rational. Test strict boundaries, including exponents above one."""
    for ga, xdelta, xkappa, sigma0 in product(
            (Q(1, 8), Q(3, 4), Q(1), Q(5), Q(99, 4)),
            (Q(-13), Q(0), Q(1, 3), Q(31, 32)),
            (Q(-7), Q(0), Q(11, 8), Q(199, 100)),
            (Q(0), Q(2), Q(7, 2), Q(399, 100))):
        delta, kappa, sigma = xdelta*ga, xkappa*ga, sigma0*ga
        z = (ga+max(delta, kappa/2, sigma/4, 0))/2
        pairs = 4*z
        even = max(sigma+4*z-2*pairs, z-ga, (-1+delta)+1+3*z-pairs)
        odd = max(sigma+4*z-2*pairs, z-ga, 2*kappa+4*z-2*pairs)
        check("rank margin", 0 <= sigma < 4*z < 4*ga)
        check("even price exponent", even == max(sigma-4*z, z-ga, delta-z) < 0)
        check("odd price exponent", odd == max(sigma-4*z, z-ga, 2*kappa-4*z) < 0)
        check("inverse error exponent", ga-(1+z)/2-2-ga-z < 0)
        larger = (sigma+4*z)/2
        new_delta = z-(larger-sigma)/4
        check("stable exponent", new_delta < z and larger+2*(new_delta-z) > sigma)
        check("no closed edges", max(4*z-4*z, z-ga, z-z, 2*(2*z)-4*z) == 0)


def main():
    visible()
    powers()
    draws()
    for tag in ("untransposed is wrong", "discarding one side costs", "nondegenerate projection",
                "second side used", "zero extension", "both signs seen", "converse including equality"):
        if not counts[tag]:
            raise AssertionError(f"missing stress case {tag}")
    for tag, num in sorted(counts.items()):
        print(f"{num:5} {tag}")
    print(f"PASS {sum(counts.values())} exact checks in {len(counts)} groups")


if __name__ == "__main__":
    main()
