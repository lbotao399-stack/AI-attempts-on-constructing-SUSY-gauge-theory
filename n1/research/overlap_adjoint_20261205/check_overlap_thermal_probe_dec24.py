"""Exact finite controls for the conditional probes in Issue 305.

Li Botao, operator. OpenAI Codex GPT-6 /root.
Only the finite statements in this file are checked.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from random import Random

checks = Counter()
rng = Random(24122026)


def verify(case, value):
    if not value:
        raise AssertionError((case, checks[case]))
    checks[case] += 1


# Real two-dimensional circle blocks. D = x*I + y*J, J^2 = -I,
# chirality diag(1,-1), A = chirality*D. x^2 + y^2 = x.
def multiply(z, w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]


for i in range(-17, 18):
    r = Q(i, 9)
    x, y = r*r/(1+r*r), r/(1+r*r)
    verify("overlap circle", x*x+y*y == x)
    for j in range(1, 20):
        z = Q(j, 23)
        m = 2*z/(1+z*z)
        root = (1-z*z)/(1+z*z)
        t = m/root
        a, h = m+(1-m)*x, (1-m)*y
        v = m*m+(1-m*m)*x
        verify("whole spectrum", v == a*a+h*h and v-x == m*m*(1-x) >= 0)
        b = t*t/(x+t*t)
        factor = (1-m)/root*t/(x+t*t)
        g = b+factor*x, -factor*y
        verify("moving inverse", multiply((a, h), g) == (m, 0))
        verify("positive quadratic", (1+m)*g[0] == m+b)
        verify("norm squared", g[0]**2+g[1]**2 == b)
        if x == 0:
            verify("kernel", g == (1, 0) and b == 1)
            verify("four slots", v*(1/m)**2 == 1)


# Chebyshev inverse on the interval from u^2 through 2.
def cheb(n, x):
    a, b = Q(1), x
    for _ in range(n):
        a, b = b, 2*x*b-a
    return a


for i in range(1, 9):
    u = Q(i, 8)
    base = (2+u*u)/(2-u*u)
    for degree in range(1, 14):
        normalizer = cheb(degree, base)
        for j in range(17):
            x = u*u+(2-u*u)*Q(j, 16)
            w = base-2*x/(2-u*u)
            value = (1-cheb(degree, w)/normalizer)/x
            verify("polynomial inverse",
                   abs(1/x-value) <= 1/(u*u*normalizer))
        verify("vanishing numerator", 1-cheb(degree, base)/normalizer == 0)


# A uniform priority gives the uniform-permutation predecessor law.
# For an observable using just the first d unchanged/replaced factors
# the Bernstein expectation has degree at most d even for repeated uses.
for n in range(1, 10):
    for d in range(n+1):
        a = [0]*(n+1)
        integral = Q()
        for k in range(n+1):
            for js in combinations(range(n), k):
                v = prod((2*i-5 if i in js else i+2)**2 for i in range(d))
                integral += Q(v*factorial(k)*factorial(n-k), factorial(n+1))
                for j in range(n-k+1):
                    a[k+j] += v*(-1)**j*comb(n-k, j)
        verify("reveal degree", not any(a[d+1:]))
        verify("uniform priority", integral == sum(Q(c, j+1) for j, c in enumerate(a)))
        verify("all lines", sum(a) == prod((2*i-5)**2 for i in range(d)))
        square = sum(Q(p*q, i+j+1) for i, p in enumerate(a) for j, q in enumerate(a))
        verify("endpoint", sum(a)**2 <= (d+1)**2*square)


def poly_integral(p, q):
    return sum(Q(x*y, i+j+1) for i, x in enumerate(p) for j, y in enumerate(q))


# Shifted Legendre polynomials and the exact extremizer of the endpoint bound.
legendre = [[(-1)**(n-k)*comb(n, k)*comb(n+k, k) for k in range(n+1)]
            for n in range(18)]
for n, p in enumerate(legendre):
    for j, q in enumerate(legendre):
        verify("orthogonality", poly_integral(p, q) == Q(int(n == j), 2*n+1))
    profile = [sum((2*j+1)*legendre[j][i] for j in range(i, n+1))
               for i in range(n+1)]
    verify("sharp endpoint", sum(profile)**2 == (n+1)**2*poly_integral(profile, profile))


# Signed permutations of determinant one have the first two SO(3)
# moments. No higher-order Haar formula is inferred from this group.
rotations = []
for p in permutations(range(3)):
    parity = (-1)**sum(p[i] > p[j] for i, j in combinations(range(3), 2))
    for s in product((-1, 1), repeat=3):
        if prod(s)*parity == 1:
            rotations.append(tuple(s[i]*int(p[i] == j) for i in range(3) for j in range(3)))
verify("rotation count", len(set(rotations)) == 24)
for i in range(9):
    verify("singleton", sum(r[i] for r in rotations) == 0)
    for j in range(9):
        verify("partial trace", sum(r[i]*r[j] for r in rotations) == 8*int(i == j))


def bilinear(mat, r, h):
    return sum(r[i]*mat[9*i+j]*h[j] for i in range(9) for j in range(9))


# Unequal cells, one deterministic root and correlated quadratic entries.
root = tuple(int(i % 4 == 0) for i in range(9))
for _ in range(8):
    mats = [[rng.randrange(-6, 7) for _ in range(81)] for _ in range(4)]
    x = [bilinear(mats[0], root, r) for r in rotations]
    y = [bilinear(mats[1], r, root) for r in rotations]
    z = [bilinear(mats[2], r, r) for r in rotations]
    verify("root cross", sum(x) == sum(y) == 0)
    verify("diagonal average", Q(sum(z), len(z)) == Q(sum(mats[2][::10]), 3))
    moments = [bilinear(mats[3], r, s) for r in rotations for s in rotations]
    verify("off diagonal mean", sum(moments) == 0)
    verify("off diagonal square",
           Q(sum(v*v for v in moments), len(moments)) == Q(sum(v*v for v in mats[3]), 9))


def path(origin, offset, side):
    point = list(origin)
    place = side//3
    while place:
        for mu in range(4):
            for _ in range((offset[mu]//place % 3)*place):
                yield tuple(point), mu
                point[mu] += 1
        place //= 3


def signed_edges(origin, offset, side, period):
    return [((tuple(x % period for x in point), mu),
             -1 if mu == 3 and (point[3]+1) % period == 0 else 1)
            for point, mu in path(origin, offset, side)]


for d, length in ((3, 1), (9, 2), (27, 5)):
    for first, second in combinations(product(range(3), repeat=4), 2):
        mu = next(i for i in range(4) if first[i] != second[i])
        hi, lo = sorted((first, second), key=lambda y: y[mu], reverse=True)
        origin = tuple(rng.randrange(-2*d, 3*d) for _ in range(4))
        period = 4*d
        x = tuple(i*d+rng.randrange(d) for i in hi)
        y = tuple(j*d+rng.randrange(d-length if i == mu else d) for i, j in enumerate(lo))
        ex = signed_edges(origin, x, 3*d, period)
        ey = signed_edges(origin, y, 3*d, period)
        corner = list(origin)
        for i in range(mu):
            corner[i] += hi[i]*d
        corner[mu] += hi[mu]*d-length
        disp = tuple(length*int(i == mu) for i in range(4))
        interval = signed_edges(corner, disp, 3*d, period)
        verify("sibling occurrence", all(ex.count(e) == 1 for e in interval))
        verify("sibling exclusion", set(ey).isdisjoint(interval))
        verify("common passage", len(interval) == length)
    # A site at the very last offset of the adjacent child can spoil a
    # choice made one bond too early, before the last layer is charged.
    e = set(path((0,)*4, (d-1, 0, 0, 0), 3*d))
    verify("boundary control", ((d-2, 0, 0, 0), 0) in e and ((d-1, 0, 0, 0), 0) not in e)


for u, length in ((9, 2), (27, 4)):
    for k in (3, 9):
        for _ in range(500):
            origin = tuple(rng.randrange(-4*u, 5*u) for _ in range(4))
            child = tuple(rng.randrange(k) for _ in range(4))
            anchor = tuple(x+u*j for x, j in zip(origin, child))
            fine = tuple(rng.randrange(u-length-1) for _ in range(4))
            offset = tuple(u*j+i for i, j in zip(fine, child))
            upper = list(path(origin, tuple(u*j for j in child), k*u))
            lower = list(path(anchor, fine, u))
            verify("nested paths", list(path(origin, offset, k*u)) == upper+lower)
            verify("corridor avoidance", all(p[axis]-anchor[axis] < u-length-1 for p, axis in lower))
            verify("edge subdivision", len(upper) == u*sum(child))
            edges = list(path((0,)*4, child, k))
            expanded = []
            for p, axis in edges:
                for i in range(u):
                    point = tuple(x+u*c+i*int(j == axis) for j, (x, c) in enumerate(zip(origin, p)))
                    expanded.append((point, axis))
            verify("same edge order", upper == expanded)


# Check every power used before absorbing logarithms.
verify("strip low", Q(8, 5)-4*Q(3, 5) == -Q(4, 5))
verify("strip high", Q(8, 5)-2 == -Q(2, 5))
verify("entropy", max(-Q(1, 8), -Q(2, 5)) == -Q(1, 8))
verify("levels", Q(1, 20)-Q(1, 16) == -Q(1, 80))
verify("spectral floor", 4*Q(3, 4)-3-Q(1, 100000) < 0)
verify("diagonal balance", -4*Q(1, 128) == 4*Q(1, 128)-Q(1, 16) == -Q(1, 32))
verify("time line", max(-3*Q(1, 25), -Q(1, 5), 2*Q(1, 25)-Q(1, 5)) < -Q(1, 16))
verify("entire series", -Q(1, 64) < -Q(1, 128) < 0)
for n in range(14):
    for m in range(14):
        # Coefficients of exp(x) exp(y) (1+3y+y^2).
        left = Q((1+m)**2, factorial(n)*factorial(m))
        right = sum(Q(factor, factorial(n)*factorial(m-j))
                    for j, factor in enumerate((1, 3, 1)) if j <= m)
        verify("degree sum", left == right)

for name, count in sorted(checks.items()):
    print(name, count)
print("PASS", sum(checks.values()), "exact checks")
