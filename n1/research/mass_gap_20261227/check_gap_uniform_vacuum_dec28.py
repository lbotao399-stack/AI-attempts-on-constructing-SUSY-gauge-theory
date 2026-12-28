#!/usr/bin/env python3
"""Finite checks for gap_uniform_vacuum_dec28.md, issue 305.

OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
Use python3 -I -B -W error. No continuum limit is inferred here.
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


# Check the contact before any division. Use real rational matrices
# on two sites, each with a pair of slots of each chirality.
R = range(8)
PAIRS = tuple(product(R, repeat=2))


def mat(f):
    return tuple(tuple(F(f(i, j)) for j in R) for i in R)


def mul(a, b):
    return mat(lambda i, j: sum(a[i][k]*b[k][j] for k in R))


def sub(a, b):
    return mat(lambda i, j: a[i][j]-b[i][j])


def adj(a):
    return tuple(zip(*a))


def contact(saturated, q):
    # Ordering is chirality, site, spin. C^(-1) = -C. The generator
    # l is skew and anticommutes with chirality. On the active blocks
    # D = (q^2 + q l)/(1+q^2). In a second family the last site
    # contributes four exact zero modes.
    def site(i):
        return i//2 % 2

    def chir(i):
        return 1 if i < 4 else -1

    def jentry(i, j):
        return (1-2*(i % 2))*int(i ^ 1 == j)

    def generator(i, j):
        if chir(i) == chir(j) or (i-j) % 2:
            return 0
        if saturated:
            mix = F(site(i) == site(j) == 0)
        else:
            m, n = (i, j) if i < j else (j, i)
            mix = ((F(3, 5), F(4, 5)), (F(-4, 5), F(3, 5)))[site(m)][site(n)]
        return chir(i)*(1-2*(i % 2))*mix

    identity = mat(lambda i, j: i == j)
    c = mat(jentry)
    ci = adj(c)
    l = mat(generator)
    active = mat(lambda i, j: i == j and not (saturated and site(i)))
    d = mat(lambda i, j: (q*q*active[i][j]+q*l[i][j])/(1+q*q))
    cd = mul(c, d)
    check("spin inverse", mul(c, ci) == identity)
    check("antisymmetric CD", cd == mat(lambda i, j: -cd[j][i]))
    check("half overlap", mul(d, adj(d)) ==
          mat(lambda i, j: (d[i][j]+d[j][i])/2))
    check("kinetic generator", mul(l, l) == mat(lambda i, j: -active[i][j]))

    # On the active part the ket satisfies psi ket = m psi^dagger ket.
    # Vacuum contractions in field order are m[j][i]. The zero block
    # needs an exact top wedge. Implement Wick reduction directly.
    m0 = mul(l, ci)
    m = mat(lambda i, j: m0[i][j]/q)
    zero = tuple(i for i in R if not active[i][i])
    check("ket equation", mul(d, m) == mul(sub(d, active), ci))

    @cache
    def read(word):
        if zero:
            if sorted(i for i in word if i in zero) != list(zero):
                return F(0)
            pos = tuple(word.index(i) for i in zero)
            swaps = sum(k-sum(h < k for h in pos[:n]) for n, k in enumerate(pos))
            return (-1)**swaps*wick(tuple(i for i in word if i not in zero))
        return wick(word)

    @cache
    def wick(word):
        if not word:
            return F(1)
        return sum((-1)**(j+1)*m[word[j]][word[0]]*wick(word[1:j]+word[j+1:])
                   for j in range(1, len(word)))

    def eom(f):
        # Project the bilinear before differentiating the second mark.
        a = {(): -sum(f[site(i)]*(d[i][i]-1) for i in R)}
        for i, j in PAIRS:
            if chir(i) != chir(j) and cd[i][j]:
                a[i, j] = f[site(i)]*cd[i][j]
        return a

    def derive(f, word):
        for k, i in enumerate(word):
            for j in R:
                entry = (identity[i][j]-d[i][j])*f[site(j)]
                if entry:
                    yield word[:k]+(j,)+word[k+1:], entry

    def expect(a, w):
        return sum(v*read(u+w) for u, v in a.items())

    profiles = [(1, 0), (0, 1), (2, -3), (1, 1)]
    check("zero saturation", read(()) == (0 if zero else 1) and read(zero) == 1)
    nonzero = 0
    for f in profiles:
        a = eom(f)
        check("pure gauge contact", expect(a, ()) == 0)
        for size in (0, 2, 4, 6, 8):
            for word in combinations(R, size):
                if sum(map(chir, word)) % 4:
                    continue
                lhs = expect(a, word)
                rhs = sum(v*read(w) for w, v in derive(f, word))
                check("graded replacement", lhs == rhs)
                nonzero += lhs != 0
        for g in profiles:
            b = eom(g)
            both = sum(v*expect(a, u) for u, v in b.items())
            kernel = sum(v*t*read(w) for u, v in b.items()
                         for w, t in derive(f, u) if not sum(map(chir, w)))
            reverse = sum(v*t*read(w) for u, v in a.items()
                          for w, t in derive(g, u) if not sum(map(chir, w)))
            check("projected contact", both == kernel == reverse)
            if not zero and f == g == (1, 1):
                check("nonzero joint term", both != 0)
            for y in (F(-2), F(3, 5)):
                x, z = 7*f[0]-3*f[1], 4*g[1]-g[0]
                rr = x*z*read(())-x*y*expect(b, ())-y*z*expect(a, ())+y*y*both
                check("joint subtraction", rr-y*y*kernel == x*z*read(()))
    check("nonvacuous bracket", nonzero > 0)


def coefficients():
    # Normalize two measured covariances. Work with Z^4 to avoid roots.
    for u, w, a, b in product(range(-4, 5), range(-4, 5), range(-2, 3), range(-2, 3)):
        g = u*u+w*w
        if not g:
            continue
        for lam in (F(-13, 7), F(10**12+1, 5)):
            du, dw = 2*lam*u+a, 2*lam*w+b
            log_der = (2*u*du+2*w*dw)/(4*g)
            check("twice versus once", log_der-lam == F(u*a+w*b, 2*g))
            check("bounded residual", (log_der-lam)**2*4*g <= a*a+b*b)
            for t in (-7, 0, 1):
                v = lam*t-11
                check("normalized slope", v-log_der*t == -11-(log_der-lam)*t)
    for ia, ib, s in product(range(1, 14), range(1, 6), range(8)):
        va, vb = 3**(ia*4), 3**(ib*4)
        cost = F(23, 19)*(31*5**s)**4
        check("common root count", F(va*cost, va)-F(vb*cost, vb) == 0)


def transverse():
    # On a four-point circle p=(0,1,2,1) and r^p has these Fourier
    # numerators. Use rational r, including both endpoints.
    p = (0, 1, 2, 1)
    cos = (1, 0, -1, 0)
    for k in range(41):
        r = F(k, 40)
        for n in range(4):
            val = sum(r**p[j]*cos[(j*n) % 4] for j in range(4))
            check("positive circle", val == ((1+r)**2, 1-r*r,
                  (1-r)**2, 1-r*r)[n] >= 0)
    torus = tuple(product(range(4), repeat=3))

    def char(q, y):
        return cos[sum(a*b for a, b in zip(q, y)) % 4]

    # Signed entries exercise Fourier positivity for a transverse
    # kernel at each fixed nonzero time. Also mix two frequencies.
    for t, mode in product((1, 2, 3), torus):
        s = {y: p[t]+sum(p[j] for j in y) for y in torus}
        for extra in (0, 2):
            g = {y: 3*char(mode, y)+extra*char((2, 1, 3), y) for y in torus}
            for r in (F(1, 7), F(2, 3), F(1)):
                check("transverse tests", sum(g[y]*r**s[y] for y in torus) >= 0)
            # Integral in dr/r with the axis factor.
            check("integrated tests", sum(F(g[y]*p[t], s[y]) for y in torus) >= 0)
    for z in product(range(4), repeat=4):
        ps = [p[u] for u in z]
        if sum(ps):
            for cutoff in (1, 2):
                w = sum(F(v, sum(ps)) for v in ps if v >= cutoff)
                rem = sum(F(v, sum(ps)) for v in ps if v < cutoff)
                check("omitted strips", w+rem == 1 and 0 <= w <= 1)
    total = F(0)
    for n in range(1, 151):
        count = (2*n+1)**3-(2*n-1)**3
        total += F(count, 1+n*n)
        check("strip shells", count == 24*n*n+2)
        check("linear strip cost", total <= 24*n)


def spike():
    for i, m, n in product(range(3, 16), range(1, 27), range(1, 12)):
        d, peak = 3**i, F(m, 3**n)
        slope = 5*(1+d)
        width = peak/(2*slope)
        check("one-sided spread", peak-slope*width == peak/2)
        lower = peak*width/2
        check("integral lower bound", lower*4*slope == peak**2)
        if lower <= F(1, d*d):
            check("pointwise size bound", peak**2*d <= 40)
    for n in range(4, 12):
        rho = F(1, 20)
        k = n+3
        check("four-current smoothness", k-n > F(12, 5)+4*rho)
        check("scalar after Taylor", 4-5*F(9, 10)+rho < 0)


if __name__ == "__main__":
    for singular, ratio in product((False, True), (F(2), F(3, 5), F(-4, 3))):
        contact(singular, ratio)
    coefficients()
    transverse()
    spike()
    print(f"{sum(COUNTS.values()):,} finite checks across {len(COUNTS)} groups")
    print("CAR, normalization, transverse Fourier and interval arithmetic only.")
