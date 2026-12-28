#!/usr/bin/env python3
"""Finite algebra for gap_local_ward_dec28.md, issue 305.

OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
Use python3 -I -B -W error. These are not cutoff or continuum tests.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product


COUNTS = Counter()


def check(group, condition):
    if not condition:
        raise AssertionError(group)
    COUNTS[group] += 1


# Two test positions with a pair of spin slots in each
# chirality. The signs of C are opposite on the two Weyl subspaces.
R = range(8)


def matrix(f):
    return tuple(tuple(F(f(i, j)) for j in R) for i in R)


def mul(a, b):
    return matrix(lambda i, j: sum(a[i][k]*b[k][j] for k in R))


def chir(i):
    return 1 if i < 4 else -1


def sign(word):
    return (-1)**sum(a > b for a, b in combinations(word, 2))


C = matrix(lambda i, j: -chir(i)*(1-2*(i % 2))*int((i ^ 1) == j))
CI = tuple(zip(*C))
I = matrix(lambda i, j: i == j)


def wick(a):
    @cache
    def pf(w):
        if not w:
            return F(1)
        return sum((-1)**(k+1)*a[w[0]][w[k]]*pf(w[1:k]+w[k+1:])
                   for k in range(1, len(w)))
    return pf


def integral(a):
    pf = wick(a)

    @cache
    def value(w):
        if len(set(w)) != len(w):
            return F(0)
        rest = tuple(i for i in R if i not in w)
        return sign(w+rest)*pf(rest)
    return value


def mass(q, kind):
    # l^2 = -1 on the active blocks. Include kernels of nullity
    # four (two signs of index, and a balanced block) and eight.
    def gen(i, j):
        if chir(i) == chir(j) or (i-j) % 2:
            return F(0)
        a, b = (i, j) if i < j else (j, i)
        if kind == "regular":
            return chir(i)*((F(3, 5), F(4, 5)), (F(-4, 5), F(3, 5)))[a//2][b//2-2]
        if kind == "balanced":
            return F(chir(i)*int(i % 4 < 2 and j % 4 < 2))
        return F(0)

    l = matrix(gen)
    ll = mul(l, l)

    def entry(i, j):
        if kind in ("plus", "minus"):
            return int(i == j and (chir(i) > 0) == (kind == "minus"))
        return (q*l[i][j]-q*q*ll[i][j])/(1+q*q)

    d = matrix(entry)
    cd = mul(C, d)
    check("CD skew", all(cd[i][j] == -cd[j][i] for i, j in product(R, repeat=2)))
    check("half overlap", mul(d, tuple(zip(*d))) ==
          matrix(lambda i, j: (d[i][j]+d[j][i])/2))
    dd = matrix(lambda i, j: C[i][j]-cd[i][j])
    bare = integral(cd)
    aux = wick(CI)

    @cache
    def centered(w):
        # Independent augmentation by the auxiliary Gaussian. In
        # field order it has covariance +C^{-1}.
        if len(set(w)) != len(w):
            return F(0)
        value = F(0)
        for size in range(0, len(w)+1, 2):
            for pos in combinations(range(len(w)), size):
                rest = tuple(i for i in range(len(w)) if i not in pos)
                value += sign(pos+rest)*bare(tuple(w[i] for i in pos))*aux(
                    tuple(w[i] for i in rest))
        return value

    # Degree at most four, so the centered four-point stencil
    # differentiates the Pfaffians exactly.
    coeff = {-2: 1, -1: -8, 1: 8, 2: -1}
    tilted = {k: integral(matrix(lambda i, j: cd[i][j]+k*dd[i][j]))
              for k in coeff}

    def deriv(w):
        return sum(F(b, 12)*tilted[k](w) for k, b in coeff.items())

    check("mass vacuum", deriv(()) == 0)
    check("oriented rank", (bare(()) != 0) == (kind == "regular"))
    active = extra = False
    for i, j in combinations(R, 2):
        w = (i, j)
        if kind != "regular":
            check("singular quadratic", bare(w) == 0)
        slope = deriv(w)
        insertion = sum(dd[k][h]*bare(w+(k, h)) for k, h in combinations(R, 2))
        check("exact derivative", insertion == slope)
        # Four exterior letters carry i^4=1; two carry i^2=-1.
        measured = sum(C[k][h]*centered(w+(k, h)) for k, h in combinations(R, 2))
        check("linear K term", slope == measured-centered(w))
        if chir(i) == chir(j):
            check("same chirality derivative", slope == measured and centered(w) == 0)
            active |= slope != 0
        else:
            extra |= slope != measured
    check("opposite correction present", extra == (kind == "regular"))
    check("four-mode response", active == (kind != "empty"))


AXES = range(4)
PLANES = tuple(combinations(AXES, 2))


def trace(w):
    # In the irreducible Euclidean representation only the scalar
    # part contributes to a trace.
    return 4*sign(w) if all(w.count(i) % 2 == 0 for i in AXES) else 0


def reflect():
    for axis in AXES:
        spin = tuple(AXES)+(axis,)
        for k in AXES:
            check("spin reflection", trace(spin[::-1]+(k,)+spin+(k,)) ==
                  4*(-1 if k == axis else 1))
    for (i, j), mu, mask in product(PLANES, AXES, range(16)):
        tail = tuple(t for t in AXES if (mask >> t) & 1)
        s = trace((i, j, mu)+tail)
        g = trace((mu, i, j)+tail)
        t = int(mu == i)*trace((j,)+tail)-int(mu == j)*trace((i,)+tail)
        check("current identity", s+2*t == g)


def kernel(y):
    # Suppress the powers of pi. H is the negative Hessian of
    # 1/(4 |y|^2) per color. Apply both curls.
    r = sum(x*x for x in y)
    h = tuple(tuple(F(i == j, 2*r**2)-F(2*y[i]*y[j], r**3)
                    for j in AXES) for i in AXES)

    def curl(i, j, k, l):
        return 3*((j == l)*h[i][k]-(i == l)*h[j][k]
                  -(j == k)*h[i][l]+(i == k)*h[j][l])

    for mu in AXES:
        chi = ss = tt = F(0)
        for (i, j), kl, a in product(PLANES, PLANES, AXES):
            c = curl(i, j, *kl)*F(y[a], r**2)
            if not c:
                continue
            end = (a,)+kl
            chi += c*trace((mu, i, j)+end)
            ss += c*trace((i, j, mu)+end)
            tt += c*((mu == i)*trace((j,)+end)-(mu == j)*trace((i,)+end))
        check("vector spin trace", chi == F(-72*y[mu], r**4))
        check("Ward T", tt == F(-36*y[mu], r**4))
        check("Ward S", ss == 0)
        check("Short covariance", 4*chi == F(-288*y[mu], r**4))
    div = sum(F(1, r**4)-F(8*x*x, r**5) for x in y)
    check("divergence Ward units", -72*div == F(288, r**4))
    check("divergence Short units", -288*div == F(1152, r**4))
    if y[3] > 0:
        check("separated signs", chi < 0 < -72*div)


def normalization():
    for depth, index, peak in product(range(1, 17), range(-3, 4), (1, 2, 7)):
        a = F(1, 32*9**depth)
        alpha, b, p = F(index, 6), F(5, 2), F(13, 7)
        err = F(1, 12**depth)
        for ratio in (F(4**depth), F(1), F(1, 4**depth)):
            j = ratio*b
            t = (peak-ratio*err)/(2-alpha)
            s = peak-2*t
            tau1 = a**9*b*b*t
            s1 = a**9*b*b*s
            c2 = -a**8*b*b*peak
            astar = -s1/tau1
            check("fitted residual", s1+alpha*tau1 == a**9*j*b*err)
            check("lower bound", -c2*tau1 >= a**17*b**4/4)
            check("bare tilt", astar-alpha == -ratio*err/t)
            check("vector convergence", abs(astar-alpha)*(1+1/ratio)
                  <= 4*(1+ratio)*err)
            for ds, dt in ((-2, 1), (1, 0), (1, 3)):
                dp = ds*tau1-dt*s1
                dm = dp/(-c2*tau1)
                value = (ds+astar*dt)/(a**9*j*b*p)
                check("slope scaling", dm/(a*p*ratio) == value/peak)


if __name__ == "__main__":
    for q0, rank in product((F(2), F(-4, 3), F(1, 5)),
                            ("regular", "plus", "minus", "balanced", "empty")):
        mass(q0, rank)
    reflect()
    for point in product(range(-1, 2), repeat=4):
        if any(point):
            kernel(point)
    normalization()
    print(f"{sum(COUNTS.values()):,} finite checks across {len(COUNTS)} groups")
    print("Pfaffian, Clifford, free kernels and fit arithmetic only.")
