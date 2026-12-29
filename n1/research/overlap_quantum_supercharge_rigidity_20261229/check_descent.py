"""Exact checks of descent.md: d_1 is the commutator of d_0 with the tree-level product of separated letters.

    python3 -I -B check_descent.py

Kernels act on plane waves. For letters at z, w and output momenta p, q the four exponentials
e^{z.p+z.q}, e^{z.p+w.q}, e^{w.p+z.q}, e^{w.p+w.q} are independent over rational functions, so an identity is
checked coefficient by coefficient at random rational points. No series is truncated.
"""
import random
from fractions import Fraction as Q
from itertools import product

rng = random.Random(1229)
COL = range(3)
count = 0


def ok(value, what):
    global count
    if not value:
        raise SystemExit("FAIL " + what)
    count += 1


def f(a, b, c):
    if len({a, b, c}) != 3:
        return 0
    return 1 if (a-b) % 3 == 2 else -1


def vec():
    return tuple(Q(rng.randrange(1, 40), rng.randrange(1, 9))*rng.choice((1, -1)) for _ in range(2))


def dot(x, y):
    return x[0]*y[0]+x[1]*y[1]


def plus(x, y):
    return (x[0]+y[0], x[1]+y[1])


def add(out, key, value):
    if value:
        out[key] = out.get(key, 0)+value
        if not out[key]:
            del out[key]


# A field at one point: 'z' or 'w'. The product kernel G(r) = coefficient * (e^{z.r} - e^{w.r}).
def g(chart, zeta, r):
    line = 1/dot(zeta, r)
    return r[0]/zeta[1]*line if chart == 2 else -r[1]/zeta[0]*line


def commutator(chart, zeta, p, q, a, b, ghost):
    """[d_0, Y] on b^A(z) b^B(w) -> c^D(p) b^E(q), or on c^A(z) b^B(w) -> c^D(p) c^E(q) (coefficient of c^D c^E, not symmetrized).
    Exponentials are keyed by (point of p, point of q)."""
    out = {}
    r = plus(p, q)
    for d, e in product(COL, repeat=2):
        for c in COL:
            v = f(a, b, c)
            if v and f(c, d, e):
                s = v*f(c, d, e)*g(chart, zeta, r)*(Q(1, 2) if ghost else 1)
                add(out, (d, e, 'zz'), s)
                add(out, (d, e, 'ww'), -s)
        gp, gq = g(chart, zeta, p), g(chart, zeta, q)
        for x in COL:
            if not ghost:
                # d_0 b^A(z) = f_{AXY} c^X(z) b^Y(z); then Y joins one of the two with b^B(w)
                s = -f(a, d, x)*f(x, b, e)*gq
                add(out, (d, e, 'zz'), s)
                add(out, (d, e, 'zw'), -s)
                s = -f(a, x, e)*f(x, b, d)*gp
                add(out, (d, e, 'zz'), s)
                add(out, (d, e, 'wz'), -s)
                # d_0 b^B(w)
                s = -f(b, d, x)*f(a, x, e)*gq
                add(out, (d, e, 'wz'), s)
                add(out, (d, e, 'ww'), -s)
                s = -f(b, x, e)*f(a, x, d)*gp
                add(out, (d, e, 'zw'), s)
                add(out, (d, e, 'ww'), -s)
            else:
                # c^A(z) b^B(w): d_0 c^A = 1/2 f c c (two equal contributions), Y(c c) = 0, and Y(c^X(z) b^B(w)) = f_{XBC} G c^C
                s = -f(a, d, x)*f(x, b, e)*gq*-1
                add(out, (d, e, 'zz'), -s)
                add(out, (d, e, 'zw'), s)
                # d_0 b^B(w) = f_{BXY} c^X(w) b^Y(w), passing c^A(z)
                s = f(b, d, x)*f(a, x, e)*gq
                add(out, (d, e, 'wz'), -s)
                add(out, (d, e, 'ww'), s)
    return out


def triangle(zeta, p, q, a, b, ghost):
    """Equation (1) of action.md for n = 1 with the divided difference (2)."""
    out = {}
    wedge = p[0]*q[1]-p[1]*q[0]

    def divided(x, y, sign):
        # points z, w in the order given; sign = +1 for zeta = first - second
        zp, zq, zr = (sign*dot(zeta, v) for v in (p, q, plus(p, q)))
        return {x+y: -1/(zp*zq), x+x: 1/(zq*zr), y+y: 1/(zp*zr)}
    for d, e in product(COL, repeat=2):
        for first, second, pts, sign in ((a, b, 'zw', 1), (b, a, 'wz', -1)):
            # (ad_first ad_second)_{DE}, (ad_A)_{DR} = f_{ARD}
            c = sum(f(first, k, d)*f(second, e, k) for k in COL)
            if c:
                for key, v in divided(*pts, sign).items():
                    add(out, (d, e, key), -c*v*wedge*(Q(1, 2) if ghost else 1))
    return out


SWAP = {'zz': 'zz', 'ww': 'ww', 'zw': 'wz', 'wz': 'zw'}


for _ in range(6):
    z, w, p, q = vec(), vec(), vec(), vec()
    zeta = (z[0]-w[0], z[1]-w[1])
    r = plus(p, q)
    if not all((*zeta, dot(zeta, p), dot(zeta, q), dot(zeta, r))):
        continue
    ok(g(2, zeta, r)-g(1, zeta, r) == 1/(zeta[0]*zeta[1]), "the two products differ by the propagator")
    for a, b in product(COL, repeat=2):
        want = triangle(zeta, p, q, a, b, False)
        for chart in (1, 2):
            ok(commutator(chart, zeta, p, q, a, b, False) == want, f"[d_0,Y_{chart}] = d_1 on b b")
        # two output ghosts: antisymmetrize c^D(p) c^E(q)
        t = {}
        for (d, e, key), v in triangle(zeta, p, q, a, b, True).items():
            add(t, (d, e, key), v)
        for (d, e, key), v in triangle(zeta, q, p, a, b, True).items():
            add(t, (e, d, SWAP[key]), -v)
        for chart in (1, 2):
            s = {}
            for (d, e, key), v in commutator(chart, zeta, p, q, a, b, True).items():
                add(s, (d, e, key), v)
            for (d, e, key), v in commutator(chart, zeta, q, p, a, b, True).items():
                add(s, (e, d, SWAP[key]), -v)
            ok(s == t, f"[d_0,Y_{chart}] = d_1 on c b")

def check_value():
    """Spinor identities behind the residue g^2/(32 pi^2). Gaussian integers, exact in complex floats of this size."""
    sigma = ((-1j, 0, 0, -1j), (0, 1, 1, 0), (0, -1j, 1j, 0), (1, 0, 0, -1))        # sigma^mu_{a adot}, a adot = ++, +-, -+, --
    low = ((0, -1), (1, 0))                                                         # epsilon_{+-} = -1
    up = ((0, 1), (-1, 0))
    for a, b, c, d in product(range(2), repeat=4):
        ok(sum(s[2*a+c]*s[2*b+d] for s in sigma) == -2*low[a][b]*low[c][d], "completeness")
    for _ in range(20):
        x = [rng.randrange(-9, 10) for _ in range(4)]
        # x^{a adot} = x^mu sigmabar_mu^{adot a}, sigmabar^{adot a} = eps^{adot cdot} eps^{a d} sigma_{d cdot}
        xu = [[sum(x[m]*up[ad][cd]*up[a][d]*sigma[m][2*d+cd] for m in range(4) for cd in range(2) for d in range(2))
               for ad in range(2)] for a in range(2)]
        minus = [sum(low[ad][bd]*xu[1][bd] for bd in range(2)) for ad in range(2)]  # x^-_{adot}
        square = sum(v*v for v in x)
        ok(sum(minus[i]*xu[0][i] for i in range(2)) == square, "x^2 = x^-_a x^{+a}")
        for ad in range(2):
            # d_{+adot} (1/x^2) = -2 sigma^mu_{+adot} x_mu / x^4 = 2 x^-_adot / x^4
            ok(-sum(sigma[m][ad]*x[m] for m in range(4)) == minus[ad], "derivative of the propagator")
            # <f_{++} A_{-adot}> = eps^{cd} d_{+c} (-2 eps_{+-} eps_{d adot}) G = 2 d_{+adot} G
        # <c(z) b(w)> has dx^{-adot} coefficient (1/2)(1/4) 2 d_{+adot} G(w-z), G = g^2/(4 pi^2 x^2). In units of
        # g^2/(8 pi^2 x^4) this is -sigma^mu_{+adot} (w-z)_mu, and -(g^2/32 pi^2) phi is minus the numerator of phi.
        for ad in range(2):
            numerator = minus[0]*low[1][ad]-minus[1]*low[0][ad]                      # zb_1 dzb_2 - zb_2 dzb_1, zb_i = x^-_i
            ok(-sum(sigma[m][ad]*-x[m] for m in range(4)) == -numerator, "contraction of c and b with its sign")
        zeta = [-xu[0][i]/2 for i in range(2)]
        inner = zeta[0]*minus[0]+zeta[1]*minus[1]
        ok(4*inner*inner == square*square, "x^4 = 4 (zeta.zb)^2")
        # zeta_1 zeta_2 (zeta.zb) (u_2 - u_1) = -(zeta.zb)
        ok(-minus[0]*zeta[0]-minus[1]*zeta[1] == -inner, "jump of the primitive is -1/(zeta_1 zeta_2)")
        for c, ad in product(range(2), repeat=2):
            ok(sum(up[c][d]*-2*low[0][1]*low[d][ad] for d in range(2)) == 2*(c == ad), "contraction of f and A")


check_value()
print("PASS", count)
