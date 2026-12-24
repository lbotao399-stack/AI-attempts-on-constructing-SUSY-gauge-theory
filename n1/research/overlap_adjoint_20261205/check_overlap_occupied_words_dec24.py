"""Finite exterior identities in F_1009. No floating point, simulations or input data.

Evaluate quaternionic rational frames with i -> +/- sqrt(-1), using both
images for the operation induced by ordinary complex conjugation. These
checks are polynomial witnesses at the listed specializations only.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt

P = 1009
assert all(P % d for d in range(2, isqrt(P) + 1))
I = next(k for k in range(P) if k*k % P == P-1)
R = next(k for k in range(P) if k*k % P == 3)
checks = Counter()


def equal(key, x, y):
    if (x-y) % P:
        raise ValueError((key, x % P, y % P))
    checks[key] += 1


def inv(x):
    return pow(x, -1, P)


def mat(m, n, f):
    return [[f(i, j) % P for j in range(n)] for i in range(m)]


def transpose(x):
    return list(map(list, zip(*x)))


def mul(x, y):
    return [[sum(a*b for a, b in zip(row, col)) % P
             for col in zip(*y)] for row in x]


def sign(i):
    return 1-2*(i % 2)


def spin(i, j):
    return sign(i) if i ^ 1 == j else 0


def chir(n, i):
    return 1 if i < n//2 else -1


def charge(n, i, j):
    return -chir(n, i)*spin(i, j)


def loops(n):
    return (s for k in range(n+1) for s in combinations(range(n), k))


def jordan(s, i):
    return sign((s & ((1 << i)-1)).bit_count())


def car(v, i, creator):
    b = 1 << i
    return {s ^ b: jordan(s, i)*a % P for s, a in v.items()
            if bool(s & b) != creator}


def add(terms):
    result = Counter()
    for c, v in terms:
        for s, a in v.items():
            result[s] += c*a
    return {s: a % P for s, a in result.items() if a % P}


def X(n, i, v, adj=False):
    if i < n//2:
        return add([(sign(i), car(v, i ^ 1, not adj))])
    return car(v, i, adj)


def act(n, word, v, d):
    for i in reversed(word):
        v = add([(1, X(n, i, v)),
                 (d*charge(n, i, i ^ 1), X(n, i ^ 1, v, True))])
    return v


def read(n, v):
    return v.get((1 << (n//2))-1, 0)


def frame(n, depth, unit):
    # Product of rational quaternionic Householder matrices. Each vector
    # uses 1, 2i and 2 in distinct complex slots, divided by 3.
    out = mat(n, n, lambda i, j: int(i == j))
    for k in range(depth):
        t = [(3*k+1) % n, (3*k+4) % n, (3*k+6) % n]

        def cols(z):
            u = [0]*n
            u[t[0]], u[t[1]], u[t[2]] = 1, 2*z, 2
            bar = u.copy()
            bar[t[1]] = -2*z
            return mat(n, 2, lambda i, j:
                       (u[i] if j == 0 else -sign(i)*bar[i ^ 1])*inv(3))

        proj = mul(cols(unit), transpose(cols(-unit)))
        out = mul(mat(n, n, lambda i, j: int(i == j)-2*proj[i][j]), out)
    return out


def wedge(cols):
    v = {0: 1}
    for col in reversed(cols):
        v = add((a, car(v, i, True)) for i, a in enumerate(col))
    return v


def direct(n, D, root):
    # Independent Berezin side. Replace D by 1-root^2+root D root.
    A = mat(n, n, lambda i, j: charge(n, i, i ^ 1)*(
        (1-root[j]**2)*int(i ^ 1 == j)+root[i ^ 1]*D[i ^ 1][j]*root[j]))
    for i in range(n):
        for j in range(n):
            equal("charge skew", A[i][j], -A[j][i])

    @lru_cache(None)
    def pf(t):
        if not t:
            return 1
        return sum(sign(k+1)*A[t[0]][t[k]]*pf(t[1:k]+t[k+1:])
                   for k in range(1, len(t))) % P

    def coefficient(s):
        t = tuple(j for j in range(n) if j not in s)
        return sign(sum(s))*pf(t) % P  # inversion sign times source sign

    return coefficient


def mass(n, ket, root):
    for i in range(0, n, 2):
        z = -(1-root[i]**2)*charge(n, i, i+1)
        ket = add([(1, ket), (z, X(n, i, X(n, i+1, ket)))])
    return ket


def contact(n, s, v, root):
    if not s:
        return read(n, v)
    i, tail = s[0], s[1:]
    x = root[i]*contact(n, tail, X(n, i, v), root)*sign(len(tail))
    if tail and tail[0] == i ^ 1:
        x -= charge(n, i, tail[0])*contact(n, tail[1:], v, root)
    return x % P


def words():
    n = 8
    for depth in [0, 1, 2, 4, 7]:
        A, B = frame(n, depth, I), frame(n, depth, -I)
        eq = mul(transpose(B), A)
        for i in range(n):
            for j in range(n):
                equal("unitarity", eq[i][j], int(i == j))
                equal("paired", sign(j)*A[i][j ^ 1], -sign(i)*B[i ^ 1][j])
        for r in range(0, n+1, 2):
            occ = transpose(A)[:r]
            Pi = mul(transpose(occ), transpose(B)[:r]) if r else [[0]*n]*n
            D = mat(n, n, lambda i, j: Pi[i][j] if i < n//2
                    else int(i == j)-Pi[i][j])
            v = wedge(occ)
            plain = direct(n, D, [1]*n)
            for s in loops(n):
                equal("physical words", read(n, act(n, s, v, 1)), plain(s))
                if sum(chir(n, i) for i in s) != n//2-r:
                    equal("charge selection", read(n, act(n, s, v, 0)), 0)
            for a, b in [(1, 1), (0, 0), (2, 2), (2, 3), (1, 4)]:
                root = [a, a, b, b]*2
                target = direct(n, D, root)
                w = mass(n, v, root)
                for s in loops(n):
                    equal("source with mass", contact(n, s, w, root), target(s))


def row(h, i):
    # Real spin-independent coisometries 8 -> 4 -> 4. Pair ordering
    # is (+,+,-,-), each sign counting quaternionic lines.
    if h == 1:
        return {i: 1}
    j = i if i < 2 else i+2
    return {j: 3*inv(5*R**(1 if h == 3 else 2)),
            j+2: 4*inv(5*R**(1 if h == 3 else 2))}


def push(n, v):
    def output_x(i, old):
        coef = row(3, i) if n == 8 else {i: inv(R)}
        return add((a, X(n, j, old)) for j, a in coef.items())

    terms = []
    for s in loops(4):
        old = v
        for i in reversed(s):
            old = output_x(i, old)
        basis = {3: 1}
        for i in s:
            basis = X(4, i, basis, True)
        terms.append((read(n, old), basis))
    return add(terms)


def chain():
    # Mixed parity tests of a completely general input after some earlier
    # marked insertions. No assumption of a Gaussian or charge sector.
    for seed in [7, 11]:
        v = {s: pow(seed, s, P) for s in range(256)}
        tags = [(9, i) for i in range(4)] + [(3, i) for i in range(4)]
        tags += [(1, i) for i in (0, 1, 5, 6)]

        @lru_cache(None)
        def center(s):
            w = v
            for h, i in reversed(s):
                w = add((a, X(8, j, w)) for j, a in row(h, i).items())
            return read(8, w)

        @lru_cache(None)
        def expand(s, unpaired=()):
            if not s:
                return center(unpaired)
            h, i = s[0]
            x = expand(s[1:], unpaired+s[:1])
            for k in range(1, len(s)):
                g, j = s[k]
                pairing = -sum(a*b*charge(8, p, q)
                               for p, a in row(h, i).items()
                               for q, b in row(g, j).items())
                # Fine contact plus exact unequal-width noise, source order.
                x += (sign(k-1)*pairing
                      * (1+(min(h, g)-1)//2)*expand(s[1:k]+s[k+1:], unpaired))
            return x % P

        @lru_cache(None)
        def carry(h, s):
            n = 8 if h == 1 else 4
            w = v if h == 1 else push(8 if h == 3 else 4,
                                      carry(h//3, tuple(t for t in s if t[0] < h)))
            return act(n, [i for g, i in s if g == h], w, (h+1)*inv(2*h))

        @lru_cache(None)
        def physical(h, s):
            # Independent ordinary source ket after a right word.
            # Moving the right k through the left n costs (-1)^(nk).
            n = 8 if h == 1 else 4
            w = v if h == 1 else push(8 if h == 3 else 4,
                                      physical(h//3, tuple(t for t in s if t[0] < h)))
            ids = [i for g, i in s if g == h]
            k = len(ids)
            z = act(n, ids, w, (h+1)*inv(2*h))
            return {bits: c*sign(k*(k-1)//2+k*bits.bit_count()) % P
                    for bits, c in z.items()}

        for positions in loops(len(tags)):
            selected = tuple(tags[i] for i in positions)
            coeff = read(4, carry(9, selected))
            equal("joint words", coeff, expand(selected))
            k = len(selected)
            equal("ordinary-source parity", read(4, physical(9, selected)),
                  pow(I, k-k % 2, P)*coeff)


if __name__ == "__main__":
    words()
    chain()
    print(dict(checks))
    print("PASS", sum(checks.values()), "exact checks mod", P)
