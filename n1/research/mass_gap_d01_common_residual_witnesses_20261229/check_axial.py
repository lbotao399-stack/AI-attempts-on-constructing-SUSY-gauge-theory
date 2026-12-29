"""Exact real half-overlap blocks. Check the identities on all even words."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import prod


def insist(ok, why):
    if not ok:
        raise ValueError(why)


def matrix(n, m, f):
    return [[f(i, j) for j in range(m)] for i in range(n)]


def diag(values):
    return matrix(len(values), len(values), lambda i, j: values[i] if i == j else 0)


def transpose(x):
    return [list(row) for row in zip(*x, strict=True)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True) if a and b)


def multiply(x, y):
    return [[dot(row, col) for col in transpose(y)] for row in x]


def scale(c, a):
    return [[c*x for x in row] for row in a]


def add(a, b):
    return matrix(len(a), len(a[0]), lambda i, j: a[i][j]+b[i][j])


def inverse(a):
    n = len(a)
    b = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(a)]
    for i in range(n):
        j = next(k for k in range(i, n) if b[k][i])
        b[i], b[j] = b[j], b[i]
        b[i] = [Q(t, b[i][i]) for t in b[i]]
        for k in range(n):
            if k != i and b[k][i]:
                b[k] = [x-b[k][i]*y for x, y in zip(b[k], b[i], strict=True)]
    return [row[n:] for row in b]


def border(a, l, c):
    return [x+y for x, y in zip(a, scale(-1, transpose(l)), strict=True)] + [
        x+y for x, y in zip(l, c, strict=True)]


def pf(a):
    insist(scale(-1, transpose(a)) == a, "skewness")

    @cache
    def rec(word):
        if not word:
            return 1
        return sum((-1)**(k-1)*a[word[0]][word[k]]*rec(word[1:k]+word[k+1:])
                   for k in range(1, len(word)) if a[word[0]][word[k]])

    return rec


def even(n):
    for k in range(0, n+1, 2):
        yield from combinations(range(n), k)


def blocks(nu, mobile):
    """Eight endpoint slots and one four-dimensional moving quartet."""
    n = 12
    chi = [1]*4 + [-1]*4 + [1, 1, -1, -1]
    c = matrix(n, n, lambda i, j: -chi[i]*(-1)**i if i ^ 1 == j else 0)
    d = diag([int(h*nu <= 0) for h in chi[:8]] + [mobile[0]]*4)
    for i in (8, 9):
        d[i][i+2], d[i+2][i] = mobile[1], -mobile[1]
    g = diag(chi)
    b = add(diag([1]*n), scale(-1, d))
    insist(multiply(multiply(b, g), d) == scale(-1, multiply(multiply(d, g), b)), "GW")
    insist(sum(chi[i]*b[i][i] for i in range(n)) == nu, "index")
    return c, d, chi, b


def pairs(chi, v, changes):
    """Insert all disjoint ordered pairs without referring to charge selection."""
    out = dict(v)
    for i in range(0, len(chi), 2):
        for w in out:
            if i in w or i+1 in w:
                continue
            # The two adjacent new letters pass an even number of old ones.
            out[w] += chi[i]*changes[chi[i]]*out[tuple(sorted(w + (i, i+1)))]
    return out


def sector(nu, mobile):
    c, d, chi, b = blocks(nu, mobile)
    n = len(c)
    all_rows = tuple(range(n))
    ci = scale(-1, c)
    sign = pf(c)(all_rows)
    insist(abs(sign) == 1, "reference orientation")
    # At m=0 use bordered Pfaffians. No inverse, even on a zero component.
    raw0 = pf(border(multiply(c, d), diag([1]*n), scale(-1, ci)))
    old = {w: sign*raw0(all_rows + tuple(i+n for i in w)) for w in even(n)}
    words = twists = charged = nonzero = saturated = 0
    for m in (Q(1, 11), Q(3, 5)):
        dm = add(d, scale(m, b))
        a = multiply(c, dm)
        p = sign*pf(a)(all_rows)
        insist(p == m**(abs(nu)//2)*(mobile[0] + m*m*(1-mobile[0])), "heights")
        r = inverse(a)
        k = scale(1/(1-m), add(r, scale(-1, ci)))
        cov = pf(k)
        new = pairs(chi, old, {1: m, -1: m})
        g = multiply(diag(chi), b)
        velocity = add(multiply(g, r), multiply(r, transpose(g)))
        da = add(multiply(transpose(g), a), multiply(a, g))
        insertion = scale(2*m, multiply(multiply(multiply(c, b), diag(chi)), b))
        insist(da == insertion, "bare insertion order")
        insist(multiply(multiply(r, insertion), r) == velocity, "contact sign")
        insist(velocity == add(multiply(diag(chi), k), multiply(k, diag(chi))), "two ends")
        for w, value in new.items():
            q = sum(chi[i] for i in w)
            insist(value == p*cov(w), (nu, m, w, value, p*cov(w)))
            words += 1
            nonzero += bool(value)
            charged += bool(value and q % 4)
            saturated += bool(old[w] and nu and q == nu)
            derivative = 0
            for i in range(0, n, 2):
                if i not in w and i+1 not in w:
                    derivative += 2*m*new[tuple(sorted(w+(i, i+1)))]
            insist(derivative == (nu-q)*value, ("spurion", w))
            # Vary the original quadratic, with the source contact held fixed.
            du = nu*value
            for h, i in enumerate(w):
                for jpos in range(h+1, len(w)):
                    j = w[jpos]
                    rem = w[:h]+w[h+1:jpos]+w[jpos+1:]
                    du -= (-1)**(jpos-h-1)*velocity[i][j]*new[rem]/(1-m)
            insist(du == derivative-m*q*value/(1-m), ("breaking", w))
        for z in (Q(2, 3), Q(-5, 4)):
            actual = pairs(chi, old, {s: m*z**(2*s) for s in (-1, 1)})
            opposite = pairs(chi, old, {1: -m, -1: -m})
            for w, value in new.items():
                q = sum(chi[i] for i in w)
                insist(actual[w] == z**(nu-q)*value, ("charge", w))
                insist(opposite[w] == (-1)**((q//2) % 2)*value, ("quarter turn", w))
                twists += 1
    return words, twists, charged, nonzero, saturated


def contacts(nu):
    """All restored and partially centered coefficients on shared rows."""
    c, d, _, b = blocks(nu, (Q(9, 25), Q(12, 25)))
    n = len(c)
    ci = scale(-1, c)
    sign = pf(c)(tuple(range(n)))
    count = wrong = 0
    for m in (Q(0), Q(1, 7), Q(9, 10)):
        dm = add(d, scale(m, b))
        a = multiply(c, dm)
        # Mixed repeated directions across levels. The two later ordinary
        # directions read the same increment as the two earlier ones.
        F = matrix(2, n, lambda i, j: Q((2*j+i+3) % 7 - 3, 3))
        V = matrix(4, n, lambda i, j: Q((5*j+2*(i % 2)+3) % 11 - 5, 7))
        B = matrix(2, n, lambda i, j: Q((4*j+3*i) % 5 - 2, 2))
        L = multiply(F, dm)+V+B
        U = F+V+B
        noise = matrix(8, 8, lambda i, j:
                       (-1)**i*min(3**((i-2)//2+1)-1, 3**((j-2)//2+1)-1)
                       if 2 <= i < 6 and 2 <= j < 6 and (i+j) % 2 else 0)
        units = multiply(multiply(U, ci), transpose(U))
        eq = multiply(multiply(multiply(F, dm), ci), transpose(F))
        original = multiply(multiply(V+B, ci), transpose(V+B))
        center = pf(border(a, V+B, scale(-1, original)))
        for mode in range(8):
            def keep(i, j):
                lo, hi = sorted([i, j])
                if hi < 6:
                    return True
                return bool(mode & (1 if lo < 2 else 2 if lo < 6 else 4))

            def bare(i, j):
                if max(i, j) < 2:
                    return -eq[i][j]
                return noise[i][j] - (0 if keep(i, j) else units[i][j])

            fixed = pf(border(a, L, matrix(8, 8, bare)))
            terms = matrix(8, 8, lambda i, j: noise[i][j] +
                           (units[i][j] if max(i, j) >= 2 and keep(i, j) else 0))
            restored = pf(terms)
            for w in even(8):
                expected = fixed(tuple(range(n)) + tuple(n+i for i in w))
                value = 0
                for take in even(len(w)):
                    tail = tuple(w[i] for i in range(len(w)) if i not in take)
                    if tail and min(tail) < 2:
                        continue
                    crossing = sum(i-j for j, i in enumerate(take))
                    value += ((-1)**crossing * restored(tuple(w[i] for i in take))
                              * center(tuple(range(n))+tuple(n+i-2 for i in tail)))
                insist(value*sign == expected*sign, ("restoration", m, nu, w, mode))
                if len(w) == 2 and w[0] < 2 and w[1] >= 6 and expected and m:
                    wrong += int((1-m)*value != expected)
                count += 1
    return count, wrong


if __name__ == "__main__":
    values = [sector(nu, mobile) for nu in (0, -4, 4) for mobile in
              [(Q(0), Q(0)), (Q(1), Q(0)), (Q(9, 25), Q(12, 25))]]
    totals = tuple(map(sum, zip(*values, strict=True)))
    mixes = tuple(map(sum, zip(*(contacts(nu) for nu in (0, -4, 4)), strict=True)))
    insist(all(totals) and all(mixes), (totals, mixes))
    print("PASS axial words, twists, broken, nonzero, saturated", totals,
          "mixed contacts and wrong dilations rejected", mixes)
