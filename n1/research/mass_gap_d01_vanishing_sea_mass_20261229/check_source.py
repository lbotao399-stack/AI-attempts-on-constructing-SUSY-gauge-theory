"""Exact coefficients from two independent expansions of the original Pfaffian.

The matrices below are rational blocks of the overlap circle in paired
coordinates. They cover the finite algebra, not the distribution of links.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import prod

counts = Counter()


def check(name, left, right):
    if left != right:
        raise ArithmeticError((name, left, right))
    counts[name] += 1


def submasks(mask):
    subset = mask
    while subset:
        yield subset
        subset = (subset - 1) & mask
    yield 0


def sign(s, t):
    n = 0
    while s:
        bit = s & -s
        n += ((bit - 1) & t).bit_count()
        s ^= bit
    return (-1) ** n


def zeros(n):
    return [[F(0)] * n for _ in range(n)]


def pfaffians(a):
    @cache
    def pf(s):
        if not s:
            return F(1)
        i = (s & -s).bit_length() - 1
        rest = s ^ (1 << i)
        t, total, phase = rest, F(0), 1
        while t:
            j = (t & -t).bit_length() - 1
            if a[i][j]:
                total += phase * a[i][j] * pf(rest ^ (1 << j))
            t ^= 1 << j
            phase = -phase
        return total

    return pf


def matrices(blocks, singletons, m):
    """Every block is a positive and a negative quaternion line."""
    sigma = [1, -1] * len(blocks) + [s for s, _ in singletons]
    n = 2 * len(sigma)
    D, C, kernel = zeros(n), zeros(n), zeros(n)
    for k, s in enumerate(sigma):
        C[2*k][2*k+1], C[2*k+1][2*k] = -s, s
    vacuum = F(1)
    for k, (c, u) in enumerate(blocks):
        check("circle", c*c + u*u, 1)
        q = c*c + m*m*u*u
        vacuum *= q
        for offset in (0, 1):
            i, j = 4*k + offset, 4*k + offset + 2
            D[i][i], D[j][j] = c*c, c*c
            D[i][j], D[j][i] = c*u, -c*u
            if m:
                kernel[i][i] = kernel[j][j] = m*u*u/q
                kernel[i][j], kernel[j][i] = -c*u/q, c*u/q
    for k, (_, h) in enumerate(singletons, start=2*len(blocks)):
        vacuum *= h + m * (1-h)
        for i in (2*k, 2*k+1):
            D[i][i] = h
            if m and h == 0:
                kernel[i][i] = 1/m
    action, centered = zeros(n), zeros(n)
    for i in range(n):
        for j in range(n):
            # C D_m and K_m C^{-1}.  The paired rows exchange coordinates.
            action[i][j] = C[i][i ^ 1] * (m*((i ^ 1) == j) + (1-m)*D[i ^ 1][j])
            centered[i][j] = -kernel[i][j ^ 1] * C[j ^ 1][j]
    for i in range(n):
        for j in range(n):
            check("skew", action[i][j], -action[j][i])
            check("centered skew", centered[i][j], -centered[j][i])
            if m:
                hermitian = (kernel[i][j] + kernel[j][i])/2
                check("real part", hermitian, m*sum(u*v for u, v in zip(kernel[i], kernel[j])))
    return sigma, action, centered, vacuum


def raw(blocks, singles, m):
    sigma, a, k, vacuum = matrices(blocks, singles, m)
    n = 2*len(sigma)
    pf = pfaffians(a)
    norm = prod(-s for s in sigma)  # local Pf(C) in this paired order
    coeff = {}
    all_slots = (1 << n)-1
    for s in range(1 << n):
        if s.bit_count() % 2:
            continue
        other = all_slots ^ s
        coeff[s] = ((-1)**(s.bit_count()//2) * sign(s, other) * pf(other)/norm)
    check("oriented vacuum", coeff[0], vacuum)
    return sigma, coeff, k


def local_exponential(coeff, sigma, factor):
    """Multiply an antisymmetric source by the contact exponential."""
    out = dict(coeff)
    for i, chirality in enumerate(sigma):
        pair = 3 << (2*i)
        for s in coeff:
            if s & pair == pair:
                out[s] += factor * chirality * out[s ^ pair]
    return out


def tilt(old, sigma, m):
    """Supply the complete microscopic mass lines, without filling a slot twice."""
    terms = dict(old)
    for i, chirality in enumerate(sigma):
        pair = 3 << (2*i)
        for s in old:
            if not s & pair:
                terms[s] += m * chirality * terms[s | pair]
    return terms


def line_sign(mask, sigma):
    return prod(s for i, s in enumerate(sigma) if mask >> i & 1)


def doubled(s):
    result = 0
    while s:
        i = (s & -s).bit_length()-1
        result |= 3 << (2*i)
        s ^= 1 << i
    return result


def subsets(old, sigma):
    # Full coefficient of each squared appended strength in the norm identity.
    lines = (1 << len(sigma))-1
    for forced in submasks(lines):
        marked = doubled(forced)
        for available in submasks(lines ^ forced):
            linear = sum(line_sign(forced | d, sigma) * old[marked | doubled(d)]
                         for d in submasks(available))
            norm_sq = sum(old[marked | bits]**2
                          for bits in submasks(doubled(available)) if bits.bit_count() % 2 == 0)
            check("fixed subset", (linear >= 0, linear*linear), (True, norm_sq))


def run(blocks, singles):
    sigma, old_raw, _ = raw(blocks, singles, F(0))
    old = local_exponential(old_raw, sigma, -1)
    subsets(old, sigma)
    for m in (F(1, 257), F(1, 9), F(2, 5), F(1)):
        rotated = tilt(old, sigma, m)
        physical = {s: x*(1-m)**(s.bit_count()//2) for s, x in rotated.items()}
        restored = local_exponential(physical, sigma, 1)
        _, direct, centered = raw(blocks, singles, m)
        pf = pfaffians(centered)
        for s in direct:
            check("mass and contact", restored[s], direct[s])
            check("full centered word", rotated[s], direct[0]*pf(s))
        for obs in submasks((1 << len(sigma))-1):
            norm = sum(rotated[s]**2 for s in submasks(doubled(obs)) if s.bit_count() % 2 == 0)
            bound = sum(line_sign(s, sigma) * rotated[doubled(s)] for s in submasks(obs))
            check("linear majorant", bound >= 0 and norm <= bound**2, True)
            counts["strict"] += int(norm < bound**2)


if __name__ == "__main__":
    one, zero = F(1), F(0)
    h, t = (F(3, 5), F(4, 5)), (F(5, 13), F(12, 13))
    plus, minus = (1, 0), (-1, 0)
    fixtures = [
        ([h], []), ([(one, zero), h], []), ([h, t, h], []),
        ([(zero, one), t, h], []), ([], [plus, plus, (-1, 1), (-1, 1)]),
        ([h], [minus, minus, (1, 1), (1, 1)]),
        ([h], [plus, minus, plus, minus]),
        ([h, h], [plus, minus]),
    ]
    for blocks, singles in fixtures:
        run(blocks, singles)
    if counts["strict"] < 10:
        raise ValueError("the strict majorant regime was not exercised")
    print("PASS", len(fixtures), "exact fixtures", dict(counts))
