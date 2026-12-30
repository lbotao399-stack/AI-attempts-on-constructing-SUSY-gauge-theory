"""Exact rational overlap blocks, full projectors and original Pfaffian minors."""
from fractions import Fraction as Q
from math import prod
from random import Random

COUNT = 0
SEED = 12291737


def check(test, name):
    global COUNT
    if not test:
        raise ArithmeticError(name)
    COUNT += 1


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True) if a and b), Q(0))


def vadd(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def mul(a, x):
    return tuple(a * i for i in x)


def row(x, a):
    return tuple(dot(x, v) for v in zip(*a, strict=True))


def tr(a):
    return tuple(zip(*a, strict=True))


def times(a, b, *rest):
    c = tr(b)
    result = tuple(tuple(dot(u, v) for v in c) for u in a)
    return times(result, *rest) if rest else result


def add(a, b):
    return tuple(vadd(u, v) for u, v in zip(a, b, strict=True))


def scale(c, a):
    return tuple(mul(c, x) for x in a)


def minus(a, b):
    return add(a, scale(-1, b))


def diag(x):
    return tuple(tuple(z if j == i else Q(0) for j in range(len(x)))
                 for i, z in enumerate(x))


def eye(n):
    return diag((Q(1),) * n)


def join(a, b, c, d):
    return (tuple(x+y for x, y in zip(a, b, strict=True)) +
            tuple(x+y for x, y in zip(c, d, strict=True)))


def direct(blocks):
    n = sum(map(len, blocks))
    out = []
    k = 0
    for block in blocks:
        check(all(len(x) == len(block) for x in block), "square block")
        out.extend((Q(0),)*k + x + (Q(0),)*(n-k-len(block)) for x in block)
        k += len(block)
    return tuple(out)


def pf(a):
    """Skew elimination with simultaneous row and column interchanges."""
    n = len(a)
    if n % 2:
        return Q(0)
    v = Q(1)
    a = [list(r) for r in a]
    for r in range(0, n, 2):
        j = next((j for j in range(r+1, n) if a[r][j]), None)
        if j is None:
            return Q(0)
        if j != r+1:
            v = -v
            a[j], a[r+1] = a[r+1], a[j]
            for x in a:
                x[j], x[r+1] = x[r+1], x[j]
        b = a[r][r+1]
        v *= b
        for i in range(r+2, n):
            for k in range(i+1, n):
                a[i][k] -= (a[r][i]*a[r+1][k]-a[r][k]*a[r+1][i])/b
                a[k][i] = -a[i][k]
    return v


def pairs(a, positions):
    if not positions:
        return Q(1)
    i, *tail = positions
    return sum(((-1)**j * a[i][k] * pairs(a, tail[:j]+tail[j+1:])
                for j, k in enumerate(tail)), Q(0))


def rotation(a, b):
    check(a*a+b*b == 1, "rotation")
    return ((a, -b), (b, a))


def model(data, twist):
    """Finite algebra fixtures, with mixing between different heights."""
    n = 4*len(data)
    one = eye(n)
    unit = eye(2)
    chir = diag((1, 1, -1, -1)*len(data))
    j = direct([rotation(Q(0), Q(-1))]*(2*len(data)))
    charge = scale(-1, times(j, chir))
    check(times(charge, charge) == scale(-1, one), "C inverse")
    basis = list(one)
    for p, q in ((0, 1), (2, 3), (1, 2)):
        for k in range(4):
            i, r = 4*p+k, 4*q+k
            c, s = Q(3, 5), (-1)**(twist+k//2) * Q(4, 5)
            basis[i], basis[r] = (vadd(mul(c, basis[i]), mul(s, basis[r])),
                                  vadd(mul(-s, basis[i]), mul(c, basis[r])))
    basis = tuple(basis)

    def rotate(m):
        return times(basis, m, tr(basis))

    check(times(tr(basis), basis) == one, "orthogonal frame")
    check(rotate(charge) == charge and rotate(chir) == chir, "paired frame")
    blocks = []
    grid = {}
    for c, s in data:
        check(c >= 0 and s >= 0 and c*c+s*s == 1, "unit spectral circle")
        x, y = c*c, c*s
        a = scale(x, unit)
        b = scale(y, rotation(Q(5, 13), (-1)**(len(blocks)+twist)*Q(12, 13)))
        blocks.append(join(a, b, scale(-1, tr(b)), a))
        grid[x] = None
    d = rotate(direct(blocks))
    sq = times(tr(d), d)
    check(add(d, tr(d)) == scale(2, sq), "GW")
    check(times(tr(d), chir) == times(chir, d), "chirality")
    check(times(tr(d), charge) == times(charge, d), "charge")
    check(times(chir, d, chir, d) == sq, "Hermitian square")
    for x in grid:
        grid[x] = rotate(diag(tuple(int(c*c == x) for c, _ in data for _ in range(4))))
    check(len(grid) < len(data), "collision present")
    temp = scale(0, one)
    for x, p in grid.items():
        temp = add(temp, p)
        check(p == tr(p) and times(p, p) == p, "orthoprojector")
        check(times(sq, p) == scale(x, p), "eigenspace")
        check(times(tr(p), charge) == times(charge, p), "charge-compatible projection")
        check(sum(p[i][i] for i in range(n)) == 4*sum(c*c == x for c, _ in data),
              "whole multiplicity")
    check(temp == one, "resolution")
    return one, chir, j, charge, d, grid


def height2(m, x):
    return x + m*m*(1-x)


def verify(data, twist, rng):
    one, chir, j, charge, d, grid = model(data, twist)
    n = len(one)
    zero = scale(0, one)
    for m in map(Q, (0, "1/101", "1/3", "9/10", 1)):
        z = add(scale(m, one), scale(1-m, d))
        raw = times(charge, z)
        check(tr(raw) == scale(-1, raw), "skew Berezin matrix")
        vacuum = prod(height2(m, c*c) for c, _ in data)
        check(pf(raw) == vacuum, "rank-sensitive Pfaffian")
        for x, p in grid.items():
            check(times(tr(z), z, p) == scale(height2(m, x), p), "massive square")
        if not m:
            check(vacuum == 0 and 0 in grid, "singular stratum retained")
            continue
        check(vacuum > 0, "positive sea")
        invgram = zero
        for x, p in grid.items():
            invgram = add(invgram, scale(1/height2(m, x), p))
        inv = times(invgram, tr(z))
        green = times(minus(one, d), inv)
        check(times(z, inv) == one == times(inv, z), "two-sided inverse")
        check(inv == add(one, scale(1-m, green)), "internal contact")
        check(add(green, tr(green)) == scale(2*m, times(green, tr(green))), "real part")
        check(times(tr(green), chir) == times(chir, green), "chiral reflection")
        check(times(tr(green), green) == times(green, tr(green)), "normality")
        full = times(inv, scale(-1, charge))
        check(times(raw, full) == one, "physical charge orientation")
        for x, p in grid.items():
            check(scale(height2(m, x), times(green, p, tr(green))) == scale(1-x, p),
                  "modal Gram")
            if x == 0:
                check(times(green, p) == scale(1/m, p), "whole kernel")
            if x == 1:
                check(times(green, p) == zero, "top level")
            for g in (one, green, inv):
                kernel = times(p, g, scale(-1, charge))
                check(tr(kernel) == scale(-1, kernel), "skew in each bin")
                for y, q in grid.items():
                    check(times(kernel, tr(q)) == (kernel if x == y else zero),
                          "only coincident levels")
        for sign in (1, -1):
            for _ in range(3):
                f = tuple(Q(rng.randrange(-4, 5), 5) if chir[i][i] == sign else Q(0)
                          for i in range(n))
                h = tuple(Q(rng.randrange(-5, 6), 9) for _ in range(n))
                partner = row(f, j)
                r = row(f, green)
                check(row(partner, charge) == mul(sign, f), "partner sign")
                amount = 0
                variation = 0
                for x, p in grid.items():
                    rp = row(r, p)
                    fp = row(f, p)
                    paid = sign*dot(row(rp, scale(-1, charge)), partner)
                    check(paid == m*dot(rp, rp) >= 0, "paid atom")
                    check(height2(m, x)*paid == m*(1-x)*dot(fp, fp), "exact mass dependence")
                    amount += paid
                    variation += abs(dot(row(rp, scale(-1, charge)), h))
                check(amount == m*dot(r, r), "total payment")
                check(variation**2 <= dot(r, r)*dot(h, h), "one changed end")
                check(m*m*dot(r, r) <= dot(f, f), "fixed-mass bound")
        for k in (0, 1, 2, 4, 6):
            rows = tuple(tuple(Q(rng.randrange(-6, 7), 7) for _ in range(n)) for _ in range(k))
            if k:
                ext = join(raw, tr(rows), scale(-1, rows), scale(0, eye(k)))
                entries = times(rows, full, tr(rows))
            else:
                ext, entries = raw, ()
            check(pf(ext) == vacuum*pairs(entries, list(range(k))), "one vacuum in every degree")
            if k >= 2:
                repeated = rows[:-1]+(rows[0],)
                check(pf(join(raw, tr(repeated), scale(-1, repeated), scale(0, eye(k)))) == 0,
                      "repeated raw row")


def main():
    rng = Random(SEED)
    zero, top = (Q(0), Q(1)), (Q(1), Q(0))
    x, y = (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13))
    for twist, data in enumerate(((zero, x, x, top), (zero, y, top, zero),
                                  (x, zero, top, top), (zero, x, y, y, top, zero))):
        verify(data, twist, rng)
    print(f"PASS {COUNT} exact spectral, contact, chiral and Pfaffian checks")


if __name__ == "__main__":
    main()
