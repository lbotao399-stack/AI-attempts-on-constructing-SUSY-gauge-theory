"""Exact finite upper bounds for covariant currents without an ansatz for their spin."""
from itertools import combinations, permutations
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from collections import Counter

# Letter type, number of derivatives, undotted ones, dotted ones.
degree = {'x': (1, 0), 'y': (0, 1), 'f': (2, 0), 'g': (0, 2)}
v = list(product(range(2), repeat=2))


def letters(kinds, n):
    return [(t, n, a, b) for t in kinds for a in range(degree[t][0]+n+1)
            for b in range(degree[t][1]+n+1)]


def derivative(letter, i):
    t, n, a, b = letter
    return t, n+1, a+i[0], b+i[1]


def divergence(pair, i):
    # Contract the current with a raised derivative.
    d = 1-i[0], 1-i[1]
    for j in range(2):
        new = list(pair)
        new[j] = derivative(pair[j], d)
        if new[0][0] in 'fg' and new[1][0] in 'fg':
            new.sort()
        yield tuple(new), (-1)**sum(i)


def columns(fields, symmetric):
    indices = list(combinations_with_replacement(v, 2)) if symmetric else [(i,) for i in v]
    for pair in fields:
        for ij in indices:
            col = Counter()
            for u in set((ij, ij[::-1])):
                for term, sign in divergence(pair, u[0]):
                    col[u[1:], term] += sign
            yield col


def rank(cols, prime):
    rows = {}
    for col in cols:
        col = {u: c % prime for u, c in col.items() if c % prime}
        while col:
            i = min(col)
            d = col[i]
            if i not in rows:
                rows[i] = {u: c*pow(d, -1, prime) % prime for u, c in col.items()}
                break
            for u, a in rows[i].items():
                c = (col.get(u, 0)-d*a) % prime
                if c:
                    col[u] = c
                else:
                    col.pop(u, None)
    return len(rows)


cur = list(product(letters('fg', 0), letters('xy', 0)))
ff = list(combinations_with_replacement(letters('fg', 0), 2))
xy = [p for n in range(2) for p in product(letters('x', n), letters('y', 1-n))]
for fields, sym, null in [(cur, False, 4), (ff, True, 1), (xy, True, 7)]:
    C = list(columns(fields, sym))
    ranks = [rank(C, p) for p in (101, 103, 1009)]
    print(len(C), ranks, 'kernel at most', len(C)-min(ranks))
    assert ranks == [len(C)-null]*3

# Signed subgroup multiplicities.

pairs = list(combinations(range(4), 2))


def sign(p):
    return (-1)**sum(u > v for i, u in enumerate(p) for v in p[i+1:])


n = 0
sums = [0]*6
for p in permutations(range(4)):
    for s in product((-1, 1), repeat=4):
        if sign(p)*s[0]*s[1]*s[2]*s[3] != 1:
            continue
        n += 1
        v = sum(s[i] for i in range(4) if p[i] == i)
        f = star = 0
        for i, j in pairs:
            a, b = p[i], p[j]
            u = s[i]*s[j]
            if {i, j} == {a, b}:
                f += u*(1 if a < b else -1)
            if len({i, j, a, b}) == 4:
                star += u*sign([a, b, i, j])
        A, B = 1+Q(f+star, 2), 1+Q(f-star, 2)
        assert A*B == v*v
        l, r = A-1, B-1
        m = 2+f+3*l*r+(A*A-3*A+1)+(B*B-3*B+1)
        for i, term in enumerate((f*m, f*(1+l*r), f, l*l, r*r, l*r)):
            sums[i] += term
assert n == 192 and sums == [384, 0, 0, 192, 192, 0]

# Moment of every possible skew improvement on each of six planes.
def skew(pair, a, b):
    return int(pair == (a, b))-int(pair == (b, a))


def raw(pair, i, j):
    # Coefficients of R_mu(d_nu f), differentiated once by parts.
    ans = Counter()
    for a in range(4):
        ans[j, a] -= skew(pair, a, i)
        ans[a, a] -= skew(pair, j, i)
        ans[i, a] += skew(pair, j, a)
    return ans


for pair, (i, j) in product(pairs, repeat=2):
    for r, t in product(range(4), repeat=2):
        assert (raw(pair, i, j)[r, t]-raw(pair, j, i)[r, t]
                == -2*skew(pair, j, i)*int(r == t))

# [M_A,M_B] has multiplier (AB-BA)x. Test with each basis vector x.
for A, B in product(pairs, repeat=2):
    for i, j in product(range(4), repeat=2):
        residual = sum(skew(A, i, k)*skew(B, k, j)-skew(B, i, k)*skew(A, k, j)
                       for k in range(4))
        via_flux = -sum(skew(B, k, j)*skew(A, k, i)+skew(A, k, j)*skew(B, i, k)
                        for k in range(4))
        assert residual == via_flux
print('Six moment probes, 192 signed rotations and the orbital signs passed')
