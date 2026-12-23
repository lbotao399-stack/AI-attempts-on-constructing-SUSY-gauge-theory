"""Exact finite checks. No numerical estimate of a thermal limit or score."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random


checks = Counter()
rng = Random(2702312)


def require(group, statement):
    if not statement:
        raise AssertionError(group)
    checks[group] += 1


# Coordinates in 1, -i sigma_i, stored doubled.
one = (2, 0, 0, 0)
units = list(product((-1, 1), repeat=4)) + [
    tuple(sign * 2 * (i == j) for i in range(4))
    for j in range(4)
    for sign in (-1, 1)
]
vectors = [tuple(2 * (i == j) for i in range(4)) for j in range(1, 4)]


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    z = (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
         a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)
    if any(q % 2 for q in z):
        raise ArithmeticError(z)
    return tuple(q // 2 for q in z)


def inv(x):
    return x[0], -x[1], -x[2], -x[3]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def quaternion():
    for u, v in product(units, repeat=2):
        z = mul(v, inv(u))
        require("reverse", mul(u, inv(v)) == inv(z))
        require("scalar", dot(u, v) == 2*z[0])
        for o in units[::5]:
            rotated = mul(mul(inv(o), z), o)
            for j, w in enumerate(vectors):
                lift = mul(mul(mul(o, w), inv(o)), u)
                require("orthogonal columns", dot(lift, u) == 0)
                require("ordered lift", dot(lift, v) == 2*rotated[j+1])
    for _ in range(450):
        links = {(t, x): rng.choice(units) for t in (-1, 0, 1) for x in (-1, 0)}

        def path(word):
            t = x = 0
            z = one
            for step in word:
                if abs(step) == 1:
                    t += step
                elif step == 2:
                    z = mul(z, links[t, x])
                    x += 1
                else:
                    x -= 1
                    z = mul(z, inv(links[t, x]))
            require("closed leaf", (t, x) == (0, 0))
            return z

        def relative(t, x):
            def oriented(s):
                a = links[s, x]
                return a if x == 0 else inv(a)
            return mul(oriented(t+1), inv(oriented(t)))

        q = [path(w) for w in ((1, 2, -1, -2), (2, -1, -2, 1),
                              (-1, -2, 1, 2), (-2, 1, 2, -1))]
        require("four ordered leaves", q == [
            relative(0, 0), relative(-1, 0),
            inv(relative(-1, -1)), inv(relative(0, -1))])
        for i in range(1, 4):
            # Actual q/2 on each leaf in the generator -i sigma_i/2.
            raw = Q(sum(a[i]-inv(a)[i] for a in q), 8)
            signed = sum((1 if x == 0 else -1)*relative(t, x)[i]
                         for t in (-1, 0) for x in (-1, 0))
            require("generator coefficient", raw == Q(signed, 4))


def matmul(x, y):
    yt = list(zip(*y, strict=True))
    return [[dot(row, col) for col in yt] for row in x]


def transpose(m):
    return [list(row) for row in zip(*m, strict=True)]


def sub(x, y):
    return [[a-b for a, b in zip(row, col, strict=True)]
            for row, col in zip(x, y, strict=True)]


def scale(x, t):
    return [[a*t for a in row] for row in x]


def randmat(n, m):
    return [[Q(rng.randint(-5, 5), rng.randint(1, 7))
             for _ in range(m)] for _ in range(n)]


def thermal_columns():
    for n in (19, 38, 51):
        for _ in range(10):
            lam = [Q(4, 5), Q(1), Q(5, 4)]
            mu = [Q(2, 3), Q(9, 10)]
            nu = [Q(5, 7), Q(7, 8), Q(11, 10), Q(1, 3)]
            z = sum(a**n for a in lam)

            def ratio(m, out):
                return [[entry*b/a for entry, a in zip(row, lam, strict=True)]
                        for row, b in zip(m, out, strict=True)]

            a, b = randmat(2, 3), randmat(2, 3)
            for k in (0, 1, 4, 9):
                for s, t in ((0, 1), (1, 1), (2, 3)):
                    lhs = sum(lam[j]**n * (mu[i]/lam[j])**k
                              * a[i][j]*b[i][j] for i, j in product(range(2), range(3)))
                    m1 = [[e*r**s for e, r in zip(row, lam, strict=True)] for row in a]
                    m2 = [[e*r**t*mu[i]**k for e, r in zip(row, lam, strict=True)]
                          for i, row in enumerate(b)]
                    mat = matmul(transpose(m1), m2)
                    rhs = sum(mat[j][j]*r**(n-k-s-t) for j, r in enumerate(lam))
                    require("two lengths and one trace", lhs/z == rhs/z)
            # P and J with orthogonal images in a non-coordinate frame.
            p = [[Q(r), Q(r*2), Q(-r)] for r in (1, 1, 1, 1)]
            jstar = [[Q(1), Q(1), Q(-1), Q(-1)], [Q(1), Q(-1), Q(-1), Q(1)]]
            trial = randmat(4, 3)
            diff = sub(p, trial)
            t = Q(63, 64)
            first = matmul(jstar, sub(scale(trial, t), ratio(trial, nu)))
            second = sub(scale(matmul(jstar, diff), t), ratio(matmul(jstar, diff), mu))
            last = sub(ratio(matmul(jstar, diff), mu), matmul(jstar, ratio(diff, nu)))
            lhs = matmul(jstar, ratio(p, nu))
            require("commutator order", sub(sub(scale(first, -1), second), last) == lhs)
            require("zero ratio block", matmul(jstar, p) == [[0]*3]*2)


def geometry():
    for d in (1, 3, 9):
        for b in (d, 3*d, 9*d):
            for _ in range(90):
                u = (rng.randrange(b), *(rng.randrange(d) for _ in range(3)))
                p = b // 3
                word = []
                while p:
                    word += [axis for axis in range(4) for _ in range((u[axis]//p % 3)*p)]
                    p //= 3
                cut = u[0]//d*d
                require("time prefix", word[:cut] == [0]*cut)
                require("endpoint width", len(word[cut:]) <= 4*(d-1))
                require("path endpoint", tuple(word.count(a) for a in range(4)) == u)
    for p, n in product(range(0, 12, 2), range(13)):
        r = p+n
        for v, z in product(range(r//2+1), repeat=2):
            power = Q(5*p, 2)+2*n-3*v-z
            bound = Q(p, 2)+3*(Q(r, 2)-v)+Q(r, 2)-z
            require("space-time powers", power == bound and power >= 0)
            require("surviving pairs", (power == 0) == (p == 0 and 2*v == 2*z == r))
    for b in range(1, 45):
        actual = Counter(i-j for i, j in product(range(b), repeat=2))
        require("both time orientations", actual == Counter(
            {lag: b-abs(lag) for lag in range(1-b, b)}))
        require("one zero lag", actual[0] == b)
        require("adjacent offset loss", Q(actual[0]-actual[1], 2*b) == Q(1, 2*b))


def summation():
    for num in range(1, 48):
        r = Q(num, 48)
        for k in (0, 1, 2, 5, 7, 12):
            for last in (12, 18):
                partial = sum(r**j for j in range(k, last+1))
                require("weighted tail", (1-r)*partial == r**k-r**(last+1))
                require("tail bound", partial <= r**k/(1-r))
    for d in (1, 2, 4, 8, 16, 32):
        h = Q(1, 8*d)
        kappa = Q(1, 8)
        for a in range(1, 8*d):
            gap = Q(a, 8*d)
            for chi in (Q(0), Q(2, 7), Q(1)):
                m = chi/gap
                require("filtered inverse", h*m*m <= 2*m/kappa)
                require("positive energy", (gap+h)*m*m <= (1+2/kappa)*m)
    # Zero temporal frequency. sin^2(p_i) = u_i(1-u_i/4).
    # Quadrature below is a signed-permutation orbit, not a continuum integral.
    for u in product((Q(0), Q(1), Q(2), Q(3), Q(4)), repeat=3):
        if not sum(u):
            continue
        raw = sum(a/sum(u) for a in u)/3
        cl = sum(a*(1-a/4)/sum(u) for a in u)/3
        require("permuted longitudinal weight", raw == Q(1, 3))
        require("leaf reduction", 0 <= raw-cl <= sum(u)/12)
        require("two time tails", (raw-Q(1, 2))/2 == -Q(1, 12))
    for i, j in product(range(3), repeat=2):
        signs = sum(s[i]*s[j] for s in product((-1, 1), repeat=3))
        require("spatial cross planes", signs == 8*(i == j))


def cylinder():
    for n, aspect in product((36, 108, 324), (1, 2, 3, 5, 17)):
        sizes = (n, n*aspect, n, n)
        slabs = tuple(s//6 for s in sizes)
        require("even slab counts", all(s % 2 == 0 for s in slabs))
        count = slabs[0]*slabs[1]*slabs[2]*slabs[3]
        require("occupied cell normalization", count*6**4 == n**4*aspect)
        for s in sizes:
            transverse = [6*j+(2 if j % 2 == 0 else 4) for j in range(s//6)]
            require("parallel copies avoid neighbor", min(
                (transverse[(i+1) % len(transverse)] - x) % s
                for i, x in enumerate(transverse)) >= 2)
            for d in range(1, s, 2):
                i = (s-d)//2
                require("mirror distance", (s-1-i)-i == d)
    for width in range(1, 6):
        counts = Counter()
        for labels in product(range(6), repeat=width):
            total = sum(labels)
            if total > 5:
                continue
            dim = 1
            for label in labels:
                dim *= label+1
            counts[total] += dim
        # Independent series for (1-u)^(-2*width).
        ref = [1]
        for degree in range(1, 6):
            ref.append(ref[-1]*(2*width+degree-1)//degree)
        require("multiplicity series", [counts[k] for k in range(6)] == ref)
    for k in range(1, 28):
        for b in (Q(1, 36*(k+1)), Q(1, k+1)):
            for j in range(0, 2*k+1):
                value = j + b*(2*Q(k*(k+2), 4)-Q(j*(j+2), 4))
                require("mirror loss", value <= (2-Q(1, 144))*k)
    require("neighbor minimum", 4*Q(3, 4)*Q(1, 6) == Q(1, 2))
    for q in units:
        deficit = 1-Q(q[0], 2)
        require("chord deficit", Q(dot(q[1:], q[1:]), 4)
                == 2*deficit-deficit**2)
    # Exact curl symbols on period 2 versus 4. Check traces without
    # substituting the cubic diagonal for a rectangular one.
    for periods in ((2, 2, 2, 2), (2, 4, 2, 2), (4, 4, 2, 4)):
        grid = {2: (0, 4), 4: (0, 2, 4, 2)}
        diag = Counter()
        vol = 0
        for p in product(*(grid[s] for s in periods)):
            vol += 1
            if sum(p):
                for i in range(4):
                    for j in range(i+1, 4):
                        diag[i, j] += Q(p[i]+p[j], sum(p))
        require("curl rank", sum(diag.values()) == 3*(vol-1))
        require("unequal orientations", (len(set(diag.values())) == 1)
                == (len(set(periods)) == 1))


if __name__ == "__main__":
    quaternion()
    thermal_columns()
    geometry()
    summation()
    cylinder()
    print(f"PASS {sum(checks.values())} exact checks in {len(checks)} groups")
