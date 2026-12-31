"""Two-site, two-spin-pair signed change. Independent top-pairing and Wick paths."""

from fractions import Fraction as Q
from functools import cache
from itertools import chain, product


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


# Dense rational one-particle matrices, ordered by chirality, site, pair.
def unit(n):
    return tuple(tuple(Q(i == j) for j in range(n)) for i in range(n))


def transpose(a):
    return tuple(zip(*a))


def dot(x, y):
    return sum((r * s for r, s in zip(x, y) if r and s), Q(0))


def mul(a, b):
    require(len(a[0]) == len(b), "dimension")
    bt = transpose(b)
    return tuple(tuple(dot(x, y) for y in bt) for x in a)


def scale(c, a):
    return tuple(tuple(c * x for x in row) for row in a)


def add(a, b):
    require(len(a) == len(b) and len(a[0]) == len(b[0]), "dimension")
    return tuple(tuple(r + s for r, s in zip(x, y)) for x, y in zip(a, b))


def paired(rows):
    """Real sites tensored with the identity on a quaternionic pair."""
    return tuple(tuple(Q(x) if s == t else Q(0) for x in r for t in range(2))
                 for r in rows for s in range(2))


def inverse_det(a):
    n = len(a)
    out = [list(x + y) for x, y in zip(a, unit(n))]
    d = Q(1)
    for i in range(n):
        j = next(k for k in range(i, n) if out[k][i])
        if i != j:
            out[i], out[j] = out[j], out[i]
            d = -d
        c = out[i][i]
        d *= c
        out[i] = [x / c for x in out[i]]
        for k in range(n):
            if k != i and out[k][i]:
                out[k] = [x - out[k][i] * y for x, y in zip(out[k], out[i])]
    return tuple(tuple(r[n:]) for r in out), d


# Sparse exterior algebra. Mask zero is the empty wedge.
def accumulate(v, w, factor=1):
    for key, x in w.items():
        z = v.get(key, 0) + x * factor
        if z:
            v[key] = z
        else:
            v.pop(key, None)


def letter(signed, v):
    kind, x = signed
    out = {}
    for i, c in enumerate(x):
        if c:
            bit = 1 << i
            for key, y in v.items():
                if (kind == "+") == bool(bit & key):
                    continue
                sign = -1 if (key & (bit - 1)).bit_count() % 2 else 1
                z = out.get(key ^ bit, 0) + sign * c * y
                if z:
                    out[key ^ bit] = z
                else:
                    out.pop(key ^ bit, None)
    return out


def act(word, v):
    for signed in reversed(word):
        v = letter(signed, v)
    return v


def occupy(columns, factor=1):
    return act([("+", x) for x in columns], {0: Q(factor)})


def selected(columns, mask):
    return tuple(v for i, v in enumerate(columns) if mask & (1 << i))


# One adjoint color eigenspace of a half-turn. Two fine sites, one coarse.
# Acting on either chirality S = (1/2, -1/2) on the sites.
r = Q(1, 2)
AF = paired(((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, r, -r)))
AG = paired(((r, 0), (-r, 0), (0, 1)))
D = paired(((1, 0, 0, 0), (0, -1, 0, 0), (0, 0, 1, 0), (0, 0, 0, -1)))
U = paired(((1, 0), (1, 0), (0, 1), (0, -1)))
P0 = scale(r, mul(U, transpose(U)))
P1 = mul(mul(D, P0), D)
Hc = scale(Q(1, 5), paired(((3,), (4,))))
Jc = scale(Q(1, 5), paired(((-4,), (3,))))
H = mul(Hc, transpose(Hc))
C = scale(Q(1, 6), paired(((1, 1, 0, 0), (-1, -1, 0, 0),
                           (1, 1, 0, 0), (1, 1, 0, 0))))
B = add(unit(8), C)
V = mul(B, U)
v0 = occupy(transpose(V), Q(1, 4))
v1 = occupy(transpose(mul(D, V)), Q(1, 4))


@cache
def top_pairing(mask):
    """Solve for each output coordinate by wedging the complementary test."""
    fine = selected(transpose(AF), mask)
    out = {}
    for target in range(16):
        if target.bit_count() != mask.bit_count() - 2:
            continue
        complement = target ^ 15
        test = selected(transpose(AG), complement)
        top = occupy(fine + test).get(63, 0)
        if top:
            order = selected(unit(4), target) + selected(unit(4), complement)
            out[target] = top * occupy(order)[15]
    return out


def direct(v):
    out = {}
    for key, x in v.items():
        accumulate(out, top_pairing(key), x)
    return out


# Compression in the non-normalized frame U. Each of its four columns
# has length sqrt(2), giving exactly the divisor 4 in the determinant.
A = transpose(transpose(mul(AF, V)) + transpose(mul(AG, Jc)))
Ainv, det = inverse_det(A)
K = mul(U, Ainv[:4])
T = mul(Jc, Ainv[4:])
Y = scale(-1, mul(T, mul(AG, H)))
M = mul(mul(B, K), AF)
Ep = mul(T, AF)
Eh = mul(mul(B, K), mul(AG, H))
hole = transpose(Eh)
other = add(unit(8), scale(-1, M))
coarse = occupy(transpose(mul(add(unit(4), Y), Hc)), det / 4)


@cache
def open_letter(a):
    kind, vec = a
    mat = Ep if kind == "+" else hole
    return kind, tuple(dot(row, vec) for row in mat)


@cache
def contraction(a, b):
    if a[0] == b[0]:
        return Q(0)
    x, y, mat = (a[1], b[1], M) if a[0] == "+" else (b[1], a[1], other)
    return dot(y, tuple(dot(row, x) for row in mat))


@cache
def wick(word):
    if not word:
        return coarse
    out = letter(open_letter(word[0]), wick(word[1:]))
    for j, b in enumerate(word[1:], 1):
        c = contraction(word[0], b)
        if c:
            accumulate(out, wick(word[1:j] + word[j + 1:]), c if j % 2 else -c)
    return out


def coordinate(kind, i):
    return kind, unit(8)[i]


def project(signed, p):
    kind, x = signed
    z = tuple(dot(row, x) for row in p)
    return kind, tuple(a - b for a, b in zip(x, z)) if kind == "+" else z


def change():
    # The second-site action on Fock space is the product of (1 - 2 n_i).
    factors = [(1, ())]
    for i in (2, 3, 6, 7):
        n = (coordinate("+", i), coordinate("-", i))
        factors += [(-2 * c, w + n) for c, w in factors]
    return factors


def evaluate():
    require(mul(Ainv, A) == unit(6) and det > 0, "positive compression")
    require(P0 != P1 and add(P0, P1) == unit(8), "distinct projections")
    require(mul(C, P0) == C and mul(P0, C) == scale(0, C), "graph")
    require(M == mul(M, M) and M != transpose(M), "oblique projection")
    require(mul(transpose(hole), Ep) == scale(0, unit(8)), "open CAR")
    require(direct(v0) == coarse and coarse and Y != scale(0, Y), "displaced wedge")
    require(not direct(v1), "singular incoming vacuum")
    factors = change()
    changed = {}
    for c, word in factors:
        accumulate(changed, act(word, v0), c)
    require(changed == v1, "comparison identity")

    alphabet = tuple((a, x) for a in "+-" for x in unit(8))
    # Include coincident letters and opposite orders from the start.
    count = 0
    for word in chain.from_iterable(product(alphabet, repeat=k) for k in range(4)):
        require(wick(word) == direct(act(word, v0)), ("ordinary", word))
        count += 1
    print("PASS", count, "ordinary words, lambda", det / 4, "and nonzero graph")
    wick.cache_clear()

    def computed(raw, incoming, p):
        coeff = {}
        prefix = raw + tuple(project(a, p) for a in incoming)
        for c, word in factors:
            accumulate(coeff, wick(prefix + word), c)
        return coeff

    # A raw letter if present, followed by incoming arguments on P1
    # or its complement, followed by the whole signed change polynomial.
    surviving = wrong = marked = 0
    for x, y in product(alphabet, repeat=2):
        for raw, incoming in (((), (x, y)), ((x,), (y,))):
            trueword = raw + tuple(project(a, P1) for a in incoming)
            answer = direct(act(trueword, v1))
            require(computed(raw, incoming, P1) == answer, ("marked", raw, incoming))
            marked += 1
            surviving += bool(answer)
            wrong += computed(raw, incoming, P0) != answer
        if marked % 32 == 0:
            wick.cache_clear()
    # Each assignment of four projected types in a fixed spin-pair chart,
    # including particle and hole interleavings on both chiralities.
    four = 0
    for slots in ((4, 5, 0, 1), (0, 5, 1, 4), (7, 6, 3, 2), (0, 1, 2, 3)):
        for kinds in product("+-", repeat=4):
            incoming = tuple(coordinate(a, i) for a, i in zip(kinds, slots))
            trueword = tuple(project(a, P1) for a in incoming)
            answer = direct(act(trueword, v1))
            require(computed((), incoming, P1) == answer, ("four", incoming))
            marked += 1
            four += bool(answer)
            surviving += bool(answer)
            wrong += computed((), incoming, P0) != answer
        wick.cache_clear()
    require(four and surviving > four and wrong, "vacuous comparison")
    print("PASS", marked, "ordered marked words,", surviving,
          "survive zero vacuum,", wrong, "detect substituting P0 for P1")


if __name__ == "__main__":
    evaluate()
