#!/usr/bin/env python3
"""Exact finite tests. Gaussian rationals, no simulated physical probabilities."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import runpy

prior = Path(__file__).resolve().parent.parent / "mass_gap_u07_complete_source_rank_20261229" / "check_exact.py"
if sha256(prior.read_bytes()).hexdigest() != "d8aec6a1d2892331a186c50bb33a5c2b43daff2ff42e8f9bf3a789a6078f2ace":
    raise RuntimeError("pinned rational arithmetic changed")
if not __debug__:
    raise RuntimeError("use ordinary Python with assertions")
v = runpy.run_path(str(prior))
(Z, O, I, eye, mat, tr, adj, lin, mul, sub, zero, rank, inv, pf, row, expand, regulator, signed, check) = (
    v[k] for k in ("Z", "O", "I", "eye", "mat", "tr", "adj", "lin", "mul", "sub", "zero",
                   "rank", "inv", "pf", "row", "expand", "regulator", "signed", "check"))
v["rng"].seed(3051706)


def part(a, idx):
    return [a[i] for i in idx]


def scale(a, c):
    return [[c*x for x in r] for r in a]


def hs2(a):
    return sum(x.norm2() for r in a for x in r)


def det(a):
    """Plain Gaussian elimination, independent of both Pfaffian and inverse routines."""
    a = [s[:] for s in a]
    d = I
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return O
        if i != j:
            a[i], a[j] = a[j], a[i]
            d = -d
        t = a[i][i]
        d *= t
        for j in range(i+1, len(a)):
            b = a[j][i]*t.inv()
            for l in range(i+1, len(a)):
                a[j][l] -= b*a[i][l]
    return d


def subsets(n):
    for r in range(n+1):
        yield from combinations(range(n), r)


def quartet(s, t):
    """Overlap circle and true D=1 supported-space projection on a quaternion block."""
    if s in ("+", "-"):
        keep = 1 if s == "+" else -1
        return mat(4, 4, lambda i, j: I if i == j and v["sign"](i) != keep else O)
    c, z = s
    u = v["unitaries"](t)
    def entry(i, j):
        if i == j:
            return Z(c*c)
        if i < 2 <= j:
            return u[i][j-2]*(c*z)
        if j < 2 <= i:
            return u[j][i-2].conj()*(-c*z)
        return O
    return mat(4, 4, entry)


def actual(spectrum, m):
    k, j, _, _ = regulator(spectrum, m)
    d = v["blockadd"]([quartet(s, t) for t, s in enumerate(spectrum)])
    u = eye(len(k))
    check("centered product", mul(d, k) == mul(sub(u, d), lin(u, k, 1, -m)))
    for x in (d, scale(k, m)):
        r = lin(u, x, 1, -2)
        check("circle reflection", mul(r, adj(r)) == u)
    return d, k, j


def deletion(k, j, lines, ws, m, idx, p):
    n = len(k)
    chosen = part(lines, idx)
    u = expand(chosen)
    if not u:
        return k
    g = mul(u, k, adj(u))
    weight = p[idx]
    check("minor square", det(g) == weight**2)
    for h in (-1, 1):
        for r, i in enumerate(idx):
            pin = mat(len(u), len(u), lambda a, b:
                      Z(h) if a == b and a//2 == r else O)
            smaller = p[tuple(l for l in idx if l != i)]
            check("two deletion signs", det(lin(g, pin)) == (weight+h*smaller)**2)
    if weight == 0:
        check("null singular", rank(g) < len(u))
        for w in ws:
            check("singular extension", signed(k, j, chosen+[w]) == 0)
        return None
    a = mul(inv(g), u, k)
    r = sub(eye(n), mul(adj(u), a))
    t = mul(k, r)
    check("right projection", mul(r, r) == r)
    check("both occupied ends", zero(mul(u, t)) and zero(mul(t, adj(u))))
    check("conditioned mirror", lin(t, adj(t)) == scale(mul(t, adj(t)), 2*m))
    check("inverse mirror", lin(inv(g), adj(inv(g))) == scale(mul(a, adj(a)), 2*m))
    deletions = Q(0)
    for l, i in enumerate(idx):
        smaller = p[tuple(b for b in idx if b != i)]
        check("delete paired row", weight*m*hs2(a[2*l:2*l+2]) == 2*smaller)
        deletions += smaller
    check("delete all", weight*m*hs2(a) == 2*deletions)
    for w in ws:
        z = signed(k, j, chosen+[w])
        h = expand([w])
        check("append paired row", weight*m*hs2(mul(h, t)) == 2*z)
        for b in (-1, 1):
            check("both insert signs", weight**2 * det(lin(eye(2), mul(h, t, adj(h)), 1, b))
                  == (weight + b*z)**2)
    return t


def roster(spectrum, m, repeated=False):
    d, k, j = actual(spectrum, m)
    n = len(k)
    lines = [(s, row(n, s)) for s in (1, -1, 1, -1)]
    ws = [(s, row(n, s)) for s in (1, -1)]
    if repeated:
        lines[2] = lines[0]
        ws[1] = lines[3]
    p = {idx: signed(k, j, part(lines, idx)) for idx in subsets(len(lines))}
    cells = {idx: deletion(k, j, lines, ws, m, idx, p) for idx in p}
    for b in (0, 1):
        lhs = sum(p[tuple(i for i in idx if i != l)]*(l+1)
                  for idx in p if len(idx) % 2 == b for l in idx)
        rhs = sum(p[idx]*(i+1) for idx in p if len(idx) % 2 != b
                  for i in range(len(lines)) if i not in idx)
        check("weighted parity exchange", lhs == rhs)
    for f in (1, -1, Q(3, 2)):
        u = expand(lines)
        z = sum(f**len(idx)*p[idx] for idx in p)
        check("complete determinant", z*z == det(lin(eye(len(u)), mul(u,k,adj(u)), 1, f)))
        if f > 0:
            core = inv(lin(eye(len(u)), mul(u, k, adj(u)), 1, f))
            kf = lin(k, mul(k, adj(u), core, u, k), 1, -f)
            t = scale(eye(n), 0)
            for idx, c in cells.items():
                if c is not None:
                    t = lin(t, c, 1, f**len(idx)*p[idx])
            check("profile disintegration", t == scale(kf, z))
            check("kinetic disintegration", mul(d, t) == scale(mul(d, kf), z))
    compare(d, k, j, spectrum, m, lines, ws, cells, p)
    return cells, p


def upper(q):
    from math import isqrt
    scale = 1 << 48
    a = isqrt(Q(q).numerator*scale**2//Q(q).denominator)
    return Q(a if a*a == q*scale**2 else a+1, scale)


def lower(q):
    from math import isqrt
    scale = 1 << 48
    return Q(isqrt(Q(q).numerator*scale**2//Q(q).denominator), scale)


def native(spectrum):
    out = []
    for q in spectrum:
        if q in ("+", "-"):
            a = 1 if q == "+" else -1
            out += [0 if v["sign"](i) == a else 1 for i in range(4)]
        else:
            out += [q[0]]*4
    return out


def compare(d, k, j, spectrum, m, lines, ws, cells, p):
    n = len(k)
    full = eye(n)
    values = native(spectrum)
    h = Q(1, 2)
    low = mat(n,n,lambda i,t: I if i == t and values[i] <= h else O)
    high = sub(full,low)
    bm = lin(d, full, 1-m, m)
    dim = rank(low)
    check("whole height", mul(low,low) == low and mul(low,k) == mul(k,low))
    check("native singular squares", mul(adj(d),d) == mat(n,n,
          lambda i,t: Z(values[i]**2) if i == t else O))
    # A common observation includes the true low subspace and every row of the old roster.
    all_rows = expand(lines)
    invisible = v["orthogonal_remainder"](adj(low+all_rows))
    visible = sub(full,invisible)
    check("same projection fixes low", mul(visible, low) == low)
    check("same projection fixes old", mul(all_rows, visible) == all_rows)
    check("observer rank", rank(visible) == rank(low+all_rows) >= dim)
    f = lin([row(n,1)], [row(n,-1)], 1, Z(0,1))
    g = lin([row(n,-1)], [row(n,1)], 2, -1)
    fr, gr = mul(f, visible), mul(g, visible)
    sf = lower(hs2(f)*hs2(g))
    check("reading size", hs2(fr) <= hs2(f) and hs2(gr) <= hs2(g))
    err = lower(hs2(mul(sub(f,fr),inv(bm)))*hs2(g)) + lower(
        hs2(fr)*hs2(mul(sub(g,gr),inv(bm))))
    check("two omitted inverse tails", err <= 2*upper(hs2(f)*hs2(g))/h)
    ls = sorted(set(values))
    masks = [mat(n,n,lambda i,t: I if i == t and values[i] == a else O) for a in ls]
    pairs = [(a,b) for a in ls for b in ls]
    marks = [min(1, Q(2)*max(a,b)) for a,b in pairs]
    left, right = [mul(f,u) for u in masks], [mul(j,u,tr(g)) for u in masks]
    lr, rr = [mul(fr,u) for u in masks], [mul(j,u,tr(gr)) for u in masks]
    def entries(a,l=left,r=right):
        return [mul(x,a,y)[0][0] for x in l for y in r]
    # Do not suppose the reconstruction commutes with either K or its constrained inverse.
    w = expand(ws)
    z = scale(adj(w), Q(1)/max(1, hs2(w)))
    L = mul(sub(full,mul(z,w)),low)
    # I - ZW is a positive contraction by the Hilbert-Schmidt bound.
    charge = upper(hs2(z))
    factor = 1+charge*upper(hs2(w))
    V = 2*upper(hs2(all_rows))
    src = tr([row(n,1), row(n,-1)])
    F = [sum(p[i] for i in p if len(i)%2 == a) for a in (0,1)]
    price = [Q(0), Q(0)]
    joint = [Q(0), Q(0)]
    losses = [Q(0), Q(0)]
    extra = [Q(0), Q(0)]
    for idx, K in cells.items():
        if K is None:
            continue
        b = len(idx)%2
        old = expand(part(lines, idx))
        defects = sub(full, d)
        if old:
            gram = mul(old, k, adj(old))
            inv_g = inv(gram)
            a = mul(inv_g, old, k)
            a_rev = mul(adj(inv_g), old, adj(k))
            check("reverse HS exactly", hs2(a_rev) == hs2(a))
            alpha = 1+upper(hs2(a)*hs2(old))
            modified = sub(full, mul(adj(old),a))
            check("both elimination sides", mul(k,modified) == K)
            check("right inverse exists", mul(old,k,adj(old),inv_g) == eye(len(old)))
        else:
            alpha, modified = Q(1), full
        price[b] += m*p[idx]*alpha**2
        check("graph identity", mul(bm,K) == mul(defects,modified))
        x0 = mul(K,src)
        y0 = lin(src,x0,1,-m)
        check("constrained kinetic equation", mul(d,x0) ==
              mul(defects, lin(mul(modified,src), x0,1,-m)))
        check("exact energy shift", hs2(src) == hs2(y0)+m*m*hs2(x0))
        check("kinetic loss", hs2(mul(d,x0)) <= alpha**2*hs2(src))
        check("lost norm", h*h*hs2(mul(invisible,x0)) <= alpha**2*hs2(src))
        code = entries(K)
        other = entries(K,lr,rr)
        check("both-height contraction", sum(code,O) == mul(f,K,j,tr(g))[0][0])
        diff = sum(upper((a-b).norm2()) for a,b in zip(code,other,strict=True))
        check("split two-row variation", diff <= alpha*err)
        check("dimension-free rough", m*sum(upper(t.norm2()) for t in code)
              <= sf*(1+upper(2*len(idx))))
        deletions = sum(p[tuple(i for i in idx if i != j0)] for j0 in idx)
        add = sum(signed(k,j,part(lines,idx)+[q]) for q in ws)
        extra[b] += add
        total = sum(upper(t.norm2())*s for t,s in zip(code,marks,strict=True))
        joint[b] += m*p[idx]*total**2
        check("marked deletion price", m*p[idx]*total**2 <=
              8*sf**2*(4*m*p[idx]+2*V**2*deletions))
        rem = sub(K,mul(L,K,adj(L)))
        chargeable = sum(upper(t.norm2()) for t in entries(rem))
        losses[b] += m*p[idx]*chargeable**2
        check("arbitrary noncommuting view", m*p[idx]*chargeable**2 <=
              12*sf**2*(factor**2*(4*m*p[idx]+2*V**2*deletions)+2*charge**2*add))
    for b in (0,1):
        budget = len(lines)*F[1-b]
        check("graph aggregate", price[b] <= 2*m*F[b]+4*hs2(all_rows)*budget)
        check("two-weight aggregate", joint[b] <= 8*sf**2*(4*m*F[b]+2*V**2*budget))
        check("observer aggregate", losses[b] <=
              12*sf**2*(factor**2*(4*m*F[b]+2*V**2*budget)+2*charge**2*extra[b]))

    test_views(m,k,j,lines,ws,cells,p,low,high,entries,sf,V,F,extra)

def ridge(low,w,gain):
    n = len(low)
    h = sub(eye(n),low)
    a = scale(mul(w,low),gain)
    core = inv(lin(eye(n),mul(adj(a),a)))
    z = scale(mul(core,adj(a)),gain)
    P = sub(low,mul(z,w,low))
    check("ridge exact", P == sub(core,h) == mul(core,low))
    check("ridge self adjoint", P == adj(P))
    check("both high cuts", zero(mul(P,h)) and zero(mul(h,P)))
    rem = sub(P,mul(P,P))
    wp = mul(w,P)
    check("ridge energy identity", scale(mul(adj(wp),wp),gain**2) == rem)
    check("reconstruction energy identity", mul(z,adj(z)) == scale(rem,gain**2))
    # These square factorizations check the operator norm bounds even at equality.
    b = lin(eye(n),P,1,-2)
    check("twice residual gain", sub(eye(n),scale(mul(adj(wp),wp),4*gain**2)) ==
          mul(adj(b),b))
    check("twice inverse gain", lin(eye(n),mul(z,adj(z)),gain**2,-4) ==
          scale(mul(adj(b),b),gain**2))
    return z,P


def singular():
    c,s = Q(3,5),Q(4,5)
    d,k,j = actual([(0,1), (c,s), (1,0)], Q(1,9))
    e = eye(12)
    low = mat(12,12,lambda i,j: I if i == j and i < 4 else O)
    high = sub(e,low)
    for eps in (0, Q(1,10**15), Q(1,2), 1):
        rows = [(1,e[0]), (1,lin([e[0]], [e[4]],1,eps)[0]), (-1,e[2])]
        s0 = expand(rows)
        for huge in (0, 10**12):
            new = [(t,lin([r],[e[8+(0 if t == 1 else 2)]],1,huge)[0])
                   for t,r in rows]
            w = expand(new)
            check("rank change", rank(w) == (6 if eps else 4))
            check("spectral rank loss", rank(mul(w,low)) == 4)
            check("large raw row in unit space", hs2(w) == hs2(s0)+6*huge**2)
            check("zero filtered error", zero(mul(sub(w,s0),k)))
            check("filtered mixed column", mul(w,high,k) == mul(s0,high,k))
            for idx in subsets(len(new)):
                check("all extension minors", signed(k,j,part(new,idx)) ==
                      signed(k,j,part(rows,idx)))
            for alpha in (Q(0), Q(1), Q(10**8)):
                z,P = ridge(low,w,alpha)
                check("unit invisible to ridge", (z,P) == ridge(low,s0,alpha))
                if alpha == 1:
                    check("sharp half attained", hs2([z[2]]) == Q(1,4)
                          and hs2([mul(w,P)[4]]) == Q(1,4))


def test_views(m,k,j,lines,ws,cells,p,low,high,vary,norm,V,F,extra):
    w = expand(ws)
    # Remove unit directions from the comparison and change a nonunit component.
    keep = mat(len(k),len(k),lambda i,j: Z(Q(9,10)) if i == j and any(k[i]) else O)
    r = mul(w,keep)
    rms = upper(hs2(expand(lines)))
    loss = upper(hs2(mul(sub(w,r),k)))
    L = 2*upper(hs2(r)) + loss
    M = upper(hs2(r))*V + loss*rms
    for b in (k,adj(k)):
        check("both filtered columns", hs2(mul(w,high,b)) <= L**2)
        check("both filtered and occupied", hs2(mul(w,high,b,adj(expand(lines)))) <= M**2)
    for gain in (Q(2,3),Q(4)):
        z,P = ridge(low,w,gain)
        z0 = gain/2
        u1 = 2+z0*L
        v1 = V+z0*M
        values = [Q(0),Q(0)]
        for idx,t in cells.items():
            if t is None:
                continue
            b = len(idx)%2
            R = sub(t,mul(P,t,adj(P)))
            d = sum(upper(x.norm2()) for x in vary(R))
            lost = sum(p[tuple(i for i in idx if i != l)] for l in idx)
            fresh = sum(signed(k,j,part(lines,idx)+[q]) for q in ws)
            values[b] += m*p[idx]*d*d
            check("refined conditional price", m*p[idx]*d*d <=
                  12*norm**2*(u1**2*m*p[idx]+2*v1**2*lost+2*z0**2*fresh))
        for b in (0,1):
            check("refined price by parity", values[b] <= 12*norm**2*(
                  u1**2*m*F[b]+2*v1**2*len(lines)*F[1-b]+2*z0**2*extra[b]))


def room():
    """Nonzero low graph planes, rank equality and true low vectors outside the reading span."""
    for n0 in (31, 61, 101):
        c, s = Q(2*n0,n0*n0+1), Q(n0*n0-1,n0*n0+1)
        q, h = (c/s)**2, Q(1,2)
        for m in (Q(1,101), Q(1,997)):
            d,k,j = actual([(0,1), (c,s), (Q(3,5),Q(4,5)), (1,0)], m)
            e = eye(16)
            # Observable directions above the low plane are tilted by r.
            # Its orthogonal complement still costs >= (3/5)^2/(1+r^2).
            for r in (Q(0), Q(1,7), Q(1,4)):
                epsilon = r*r/(1+r*r)
                obs = [lin([e[i]], [e[i+4]], 1, r)[0] if i >= 4 else e[i]
                       for i in range(8)]
                obs += [obs[2], [3*t for t in obs[1]]]
                projection = sub(e, v["orthogonal_remainder"](adj(obs)))
                check("singular normalized observation", rank(obs) == rank(projection) == 8)
                blind = [lin([e[i+4]], [e[i]], 1, -r)[0] for i in range(4,8)]+e[12:]
                check("tilted null", zero(mul(obs,tr(blind))) and rank(blind) == 8)
                check("tilted margin", Q(9,25) >= h*h*(1+r*r))
                D = mul(blind,adj(d),d,tr(blind))
                check("whole hidden form", D == mat(8,8,lambda i,j: O if i != j else
                      Z(Q(9,25)+r*r*c*c if i < 4 else 1)))
                for idx in ((), (0,), (1,), (0,1)):
                    forced = [(v["sign"](2*i), e[2*i]) for i in idx]
                    u = expand(forced)
                    if u:
                        g = mul(u,k,adj(u))
                        check("exact occupied weight", signed(k,j,forced) == (1/m)**len(idx))
                        a = mul(inv(g),u,k)
                        alpha = 1+upper(hs2(a))
                        K = mul(k,sub(e,mul(adj(u),a)))
                        check("old factored", mul(u,projection) == u)
                        check("price response", u == a)
                    else:
                        K,alpha = k, Q(1)
                    # All unoccupied low coordinates are an exact kinetic q-plane.
                    S = [e[i] for i in range(8) if i//2 not in idx]
                    W = tr(S)
                    if u:
                        check("plane avoids old", zero(mul(u,W)))
                    rhs = mul(d,W)
                    # On the c-block (1-D)^*(1-D) = s^2.
                    z0 = scale(mul(adj(sub(e,d)),rhs),1/(s*s))
                    check("compressed equation", rhs == mul(sub(e,d),z0))
                    check("true low form", mul(adj(z0),z0) == mat(len(S),len(S),
                          lambda i,j: Z(q) if i == j and i >= len(S)-4 else O))
                    check("whole plane inversion", mul(K,lin(W,z0,m,1)) == W)
                    check("positive rank margin", alpha**2*(m*m+q) < (1-epsilon)*h**2)
                    check("sharp count", rank(S)+2*len(idx) == rank(obs))
                    coords = S+(adj(mul(k,adj(u))) if u else [])
                    check("injective coefficient lift", rank(mul(obs,adj(coords))) == len(coords))
                    seen = mul(S,projection,W)
                    check("tilted projection", seen == mat(len(S),len(S),
                          lambda i,j: O if i != j else Z(1 if i < len(S)-4 else Q(1)/(1+r*r))))
                    check("input angle", 1-epsilon == Q(1)/(1+r*r))
                    if r == Q(1,4) and n0 == 101 and not idx:
                        # A gap on the hidden plane alone does not give the low-space angle.
                        check("gap alone is insufficient", h*h/(1+r*r) <
                              (1-2*Q(1,50))*h*h-2*alpha**2*(m*m+q))
                    check("whole angle", h*h/(1+r*r) >=
                          (1-2*epsilon)*h*h-2*alpha**2*(m*m+q))
                    if r:
                        check("non-projective observer", mul(projection,W) != W)


def parser():
    parse = runpy.run_path(str(Path(__file__).with_name("verify.py")))["parse"]
    k = "PairObserver.verify"
    first = f"'{k}' depends on axioms: [propext,\n  Classical.choice, Quot.sound]"
    check("multiline axiom report", parse(first, [k], "Only")[k] == ["Classical.choice","Quot.sound","propext"])
    prefix = "Try this: abel_nf\n"
    check("known donor diagnostic", parse(prefix+first,[k],"XuGap.ActualU2GWAlgebra") ==
          parse(first,[k],"Only"))
    for log, names in ((prefix+first,[k]), ("", [k]), (first, []), (first+"\n"+first, [k]),
                       (first.replace("propext","extra_postulate"), [k]),
                       (first.replace("Quot.sound","propext"),[k]),
                       ("warning\n"+first,[k]), (first+"\nnoise",[k])):
        try:
            parse(log, names, "Only")
        except ValueError:
            check("reject malformed replay", True)
        else:
            raise AssertionError((log,names))



def forced():
    for c, s in ((Q(3,5), Q(4,5)), (Q(12,13), Q(5,13))):
        for m in (Q(1,3), Q(1,8), Q(1,1000)):
            d,k,j = actual([(c,s)],m)
            v0 = [(1, eye(4)[0])]
            p = signed(k,j,v0)
            g = {():Q(1),(0,):p}
            t = deletion(k, j, v0, [], m, (0,), g)
            check("native regular", rank(d) == 4)
            check("new compressed kernel", t == mat(4,4,lambda a,b:
                  Z(1/m) if a == b and a >= 2 else O))
            check("kinetic loss", hs2(mul(d,t)) == 2*c*c/m**2)
            check("odd loss budget", p == m/(m*m+(c/s)**2))
            check("odd saturation", p*m*hs2(mul(d,t)) == 2*c*c/(m*m+(c/s)**2))


def main():
    parser()
    room()
    singular()
    v1, v2 = (Q(3,5), Q(4,5)), (Q(5,13), Q(12,13))
    for spectrum in ([v1,v2], [v1,v1], ["+", "+", v2], ["-", "-", v1], [(0,1), (1,0), v2]):
        for repeat in (False, True):
            roster(spectrum, Q(1,11) if repeat else Q(2,7), repeat)
    forced()
    counts = v["counts"]
    for key, n in sorted(counts.items()):
        print(key, n)
    print("PASS", sum(counts.values()), "checks in", len(counts), "groups")


if __name__ == "__main__":
    main()
