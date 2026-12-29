"""Finite checks for the reading of overlap_order_integration_dec26.md. Standard library only."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb, exp, factorial, log
import random

count = 0


def ok(condition, label):
    global count
    count += 1
    if not condition:
        raise AssertionError(label)


# (3): |beta| / Re beta <= (1 + (6/lam)^2)^(1/2), so the density modulus costs at most 9 d / lam^2.
for lam in (F(7), F(30), F(1000)):
    for d in (1, 5, 40):
        worst = float(1 + (F(6) / lam) ** 2) ** (d / 4)
        ok(worst <= exp(float(9 * d / lam ** 2)) * (1 + 1e-12), "(3)")
    ok((F(3) / lam) / F(1, 2) == F(6) / lam, "imaginary part over real part")
    ok(F(36, 4) == 9, "constant nine")

# (2): in u = log log y the exponents are 2 j u - u^2, up to constants.
for j in (1, 5, 50):
    ok(all(2 * j * u - u * u < 0 for u in range(2 * j + 1, 2 * j + 200)), "(2)")

# Section 5: surviving Taylor terms of a short scalar.  c, l, r cost 1, 2, 3 powers of 1/L.
cost = {"c": 1, "l": 2, "r": 3}


def vanishes(term):
    n = len(term)
    c, l = term.count("c"), term.count("l")
    if n <= 1:
        return True
    if n == 2:
        return c >= 1 or l == 2
    if n == 3:
        return c == 3 or (c == 2 and l == 1)
    return n == 4 and c == 4


for degree in range(2, 9):
    left = [t for t in combinations_with_replacement("clr", degree) if not vanishes(t)]
    ok(min(sum(cost[s] for s in t) for t in left) >= 5, "five powers at degree %d" % degree)
ok(min(sum(cost[s] for s in t) for t in combinations_with_replacement("clr", 2)) == 2,
   "without the zeros the count fails")

# R >= D+1 with D >= 5 supplies the i+2 derivatives used for i <= 4.
for D in range(5, 15):
    for R in range(D + 1, D + 5):
        ok(max(i + 2 for i in range(5)) <= R, "noise remainder")
        ok(D - 2 >= 2, "moment")
ok(max(i + 2 for i in range(5)) > 5, "R = 5 would not be enough")

# Section 5: anchors against slots, and long supports.
for D in range(5, 12):
    ok(4 - D - 3 <= -1, "contracted pair")
    for d in range(4, 20, 2):
        ok(F(4) - F(3, 2) * d <= -2, "four or more slots")
ok(4 - 3 - 2 == -1, "two open ends")
for L in (3, 9, 27, 81, 243):
    for n in range(1, 40):
        if n ** 3 >= L:
            ok(L ** 5 <= n ** 15, "long support")

# Section 4: the slot optimum u = sqrt(b)/h and the matched product.
for b in (1, 4, 9, 25):
    for h in (10, 100, 1000):
        root = int(b ** 0.5)
        u = F(root, h)
        ok(F(b) / (u * h * h) == u, "optimum")
        ok(F(b) / (u * h * h) * u == F(b, h * h), "matched pair")

# (7): n^q e^-n <= q!, and plane trees with j edges are at most 4^j.
for q in range(0, 25):
    for n in range(1, 80):
        ok(q * log(n) - n <= log(factorial(q)) + 1e-12, "child factorial")
for j in range(0, 60):
    ok(comb(2 * j, j) // (j + 1) <= 4 ** j, "plane trees")

# (12): C {L (1+r/L)^P + L + r} <= (2^P + 2) (1+r)^P / L for r > L.
for P in range(2, 11):
    for L in (3, 9, 27, 81):
        for r in list(range(L + 1, L + 60)) + [L ** 2, L ** 3, 10 ** 6]:
            left = L * (1 + F(r, L)) ** P + L + r
            ok(left <= (2 ** P + 2) * F((1 + r) ** P, L), "(12)")

# (10): telescope f(z) - f(0) - sum z_mu (f(e_mu) - f(0)) into at most |z|_1^2 second differences.
rng = random.Random(305)


def step(p, mu, s):
    q = list(p)
    q[mu] += s
    return tuple(q)


for trial in range(200):
    z = tuple(rng.randint(-4, 4) for _ in range(4))
    table = {}
    f = lambda p: table.setdefault(p, rng.randint(-10 ** 6, 10 ** 6))
    zero = (0, 0, 0, 0)
    fwd = lambda p, mu: f(step(p, mu, 1)) - f(p)
    total, used, here, trail = 0, 0, zero, [zero]
    for mu in range(4):
        for _ in range(abs(z[mu])):
            sign = 1 if z[mu] > 0 else -1
            base = here if sign > 0 else step(here, mu, -1)
            # forward difference at base minus the one at zero, along the path to base
            path = [zero]
            for nu in range(4):
                for _ in range(abs(base[nu])):
                    path.append(step(path[-1], nu, 1 if base[nu] > 0 else -1))
            for p, q in zip(path, path[1:]):
                total += sign * (fwd(q, mu) - fwd(p, mu))
                used += 1
            here = step(here, mu, sign)
    ok(here == z, "path end")
    ok(total == f(z) - f(zero) - sum(z[mu] * fwd(zero, mu) for mu in range(4)), "telescope")
    norm = sum(map(abs, z))
    ok(used <= norm ** 2, "count of second differences")


# (11): powers of L for a product of m-fold box columns with weight L^{-3/2} and a coarse moment.
def spline(L, m):
    k = [F(1)]
    for _ in range(m):
        k = [sum(k[i - s] for s in range(L) if 0 <= i - s < len(k)) / L
             for i in range(len(k) + L - 1)]
    return k          # probability weights on fine sites


def sums(L, m, j, P):
    k = [L * v for v in spline(L, m)]                 # profile of height one
    centre = (len(k) - 1) // 2
    for _ in range(j):
        k = [a - b for a, b in zip(k + [F(0)], [F(0)] + k)]
    weight = lambda i: (1 + F(abs(i - centre), L)) ** P
    reverse = sum(abs(v) * weight(i) for i, v in enumerate(k))
    forward = max(sum(abs(k[i]) * weight(i) for i in range(s, len(k), L)) for s in range(L))
    return forward, reverse


m, P = 4, 3
for j in range(3):
    scaled = []
    for L in (3, 9, 27):
        f0, r0 = sums(L, m, 0, P)
        fj, rj = sums(L, m, j, P)
        forward = f0 ** 3 * fj                        # times L^{-3/2}
        reverse = r0 ** 4                             # times L^{-3/2}
        # target L^{1-j} = L^{-3/2-j} * L^{5/2}; compare L^{-3} forward * reverse with it
        scaled.append(forward * reverse / F(L) ** 3 / F(L) ** (1 - j))
    ok(max(scaled) <= 3 * min(scaled), "(11) at j = %d" % j)

print("%d finite checks pass" % count)
