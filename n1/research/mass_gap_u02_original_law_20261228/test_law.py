"""Independent small exact tests of the algebra and of the replay guards.

Run with Python 3.11+. These auxiliary matrices are regression cases.
The physical regulator and its proof are in the Lean modules.
"""
import itertools
import math
import random
import runpy
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
COUNTS = Counter()


def check(label, ok):
    if not ok:
        raise AssertionError(label)
    COUNTS[label] += 1


def expect_failure(label, fn):
    try:
        fn()
    except ValueError:
        check(label, True)
        return
    raise AssertionError(f"did not reject {label}")


def audit_guards():
    verifier = runpy.run_path(str(HERE / "verify.py"))
    sources = verifier["sources"]()
    check("audit", (len(sources), sum(len(a) for _, a in sources.values())) == (169, 1192))
    report = verifier["check_report"]
    good = "'XuGap.test' depends on axioms: [propext,\n Classical.choice, Quot.sound]"
    names = {"XuGap.test"}
    report(good, "control", names)
    for bad in ("", good + "\n" + good, good + "\nwarning", good.replace("test", "other"),
                good.replace("propext", "sorryAx"), good.replace("propext", "invented")):
        expect_failure("rejected", lambda: report(bad, "bad test", names))
    expect_failure("rejected", lambda: verifier["pinned"](HERE / "OriginalAssembly.lean", "0" * 40))


def sign(perm):
    return (-1) ** sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])


def parity_before(mask, i):
    return (-1) ** ((mask >> (i + 1)).bit_count())


def add_term(value, entries):
    for key, coefficient in entries:
        value[key] += coefficient
    return {key: coeff for key, coeff in value.items() if coeff}


@lru_cache(maxsize=8192)
def word(a, b):
    """Exterior multiplication, then all (1 + Aij e_i e_j), i < j."""
    n = len(a)
    if len(b) > n or (n-len(b)) % 2:
        return 0
    poly = {0: 1}
    for row in b:
        poly = add_term(defaultdict(int), (
            (s | (1 << j), parity_before(s, j) * x * r)
            for s, x in poly.items() for j, r in enumerate(row) if r and not (s >> j) & 1
        ))
    for i in range(n):
        for j in range(i + 1, n):
            if a[i][j]:
                pair = (1 << i) | (1 << j)
                poly = add_term(defaultdict(int, poly), (
                    (s | pair, parity_before(s, i) * parity_before(s, j) * a[i][j] * x)
                    for s, x in poly.items() if not s & pair
                ))
    return poly.get((1 << n) - 1, 0)


def permutation_word(a, b):
    n, k = len(a), len(b)
    if k > n or (n-k) % 2:
        return 0
    p = (n-k)//2
    total = sum(sign(s) * math.prod(row[s[i]] for i, row in enumerate(b)) *
                math.prod(a[s[i]][s[i+1]] for i in range(k, n, 2))
                for s in itertools.permutations(range(n)))
    return Fraction(total, 2**p * math.factorial(p))


def tr(a):
    return tuple(zip(*a))


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def mul(a, b):
    return tuple(tuple(dot(row, col) for col in tr(b)) for row in a)


def mv(a, v):
    return tuple(dot(row, v) for row in a)


def scale(x, a):
    return tuple(tuple(x*v for v in row) for row in a)


def plus(a, b):
    return tuple(tuple(x+y for x, y in zip(u, v, strict=True))
                 for u, v in zip(a, b, strict=True))


def diag(d):
    return tuple(tuple(x if i == j else 0 for j in range(len(d))) for i, x in enumerate(d))


def join(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def block(a, b, c, d):
    return join(a, b) + join(c, d)


def kernel(a, n):
    m = [[Fraction(x) for x in row] for row in a]
    pivots = []
    for j in range(n):
        r = len(pivots)
        i = next((i for i in range(r, len(m)) if m[i][j]), None)
        if i is None:
            continue
        m[r], m[i] = m[i], m[r]
        m[r] = [x / m[r][j] for x in m[r]]
        for i in range(len(m)):
            if i != r:
                m[i] = [x - m[i][j]*y for x, y in zip(m[i], m[r])]
        pivots.append(j)
    return tuple(tuple(-m[pivots.index(i)][j] if i in pivots else int(i == j)
                       for i in range(n)) for j in range(n) if j not in pivots)


def variation(a, b, t):
    return sum(word(a, b[:i] + (row,) + b[i+1:]) for i, row in enumerate(mul(b, t)))


def check_ward(a, b, t):
    r = plus(mul(tr(t), a), mul(a, t))
    e = diag([1]*len(a))
    marked = sum(r[i][j]*word(a, b+(e[i], e[j]))
                 for i in range(len(a)) for j in range(i+1, len(a)) if r[i][j])
    jac = sum(t[i][i] for i in range(len(t)))
    check("ward", variation(a, b, t) + marked == jac * word(a, b))


def generic():
    rng = random.Random(305)
    for n in (2, 4, 6, 8):
        row = lambda: tuple(rng.randrange(-2, 3) for _ in range(n))
        for active in range(0, n+1, 2):
            p = tuple(row() for _ in range(n))
            a = tuple(tuple((p[i][j] - p[j][i]) if max(i, j) < active else 0
                            for j in range(n)) for i in range(n))
            nullity = len(kernel(a, n))
            check("even", nullity % 2 == 0)
            for k in range(n+3):
                rows = tuple(row() for _ in range(k))
                b = rows if k < 2 or k % 3 else rows[:-1] + rows[:1]
                w = word(a, b)
                if n <= 6:
                    check("permutation", w == permutation_word(a, b))
                ker = kernel(b, n)
                restricted = mul(mul(ker, a), tr(ker))
                check("rank", bool(w) == (k+len(ker) == n and
                                          not kernel(restricted, len(ker))))
                check("threshold", not w or k >= nullity)
                u, v = row(), row()
                contact = sum(dot(test, v)*word(a, b[:i]+(u,)+b[i+1:]) for i, test in enumerate(b))
                check("shear", word(a, b+(u, mv(tr(a), v))) == w*dot(u, v) - contact)
                check_ward(a, b, tuple(row() for _ in range(n)))
            nonzero = any(word(a, b) for b in itertools.combinations(diag([1]*n), nullity))
            check("witness", nonzero)


def contact_sum(fn, rows, aux, kernel_matrix):
    """Choose the auxiliary labels, retain all shuffle signs, then pair."""
    k = len(rows)
    result = 0
    for m in range(0, k+1, 2):
        for used in itertools.combinations(range(k), m):
            keep = tuple(j for j in range(k) if j not in used)
            f = tuple(aux[j] for j in used)
            q = mul(mul(f, kernel_matrix), tr(f))
            result += sign(keep+used)*word(q, ())*fn(tuple(rows[j] for j in keep))
    return result


def physical_algebra():
    # Toy four-slot representation. The auxiliary Pfaffian is -1 here.
    # Divide by it explicitly. The actual even torus has unit sign.
    rng = random.Random(20261228)
    c = ((0, -1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (0, 0, -1, 0))
    g = diag((1, 1, -1, -1))
    ident, zero = diag([1]*4), diag([0]*4)
    aux = scale(-1, c)
    phase = word(aux, ())
    check("toy orientation", phase == -1)
    for a, b, s in ((1, 1, 0), (-1, -1, 0), (1, -1, 0), (-1, 1, 0),
                    (Fraction(3, 5), Fraction(-3, 5), Fraction(4, 5))):
        pol = ((a, 0, s, 0), (0, a, 0, s), (s, 0, b, 0), (0, s, 0, b))
        d = scale(Fraction(1, 2), plus(ident, mul(g, pol)))
        y = mul(g, plus(ident, scale(-1, d)))
        nu = sum(y[i][i] for i in range(4))
        form = mul(c, d)
        full = block(form, zero, zero, aux)
        generator = block(y, g, mul(g, d), zero)
        check("polarity", mul(pol, pol) == ident)
        check("axial", plus(mul(tr(y), form), mul(form, y)) == zero)
        check("doubled", plus(mul(tr(generator), full), mul(full, generator)) == diag([0]*8))
        m = Fraction(3, 7)
        dm = plus(scale(m, ident), scale(1-m, d))
        breaking = plus(mul(tr(y), mul(c, dm)), mul(mul(c, dm), y))
        check("mass", breaking == scale(2*m, mul(mul(c, plus(ident, scale(-1, d))), y)))
        for k in range(0, 9, 2):
            rows = tuple(tuple(rng.randrange(-1, 2) for _ in range(4)) for _ in range(k))
            moving = tuple(tuple(rng.randrange(-1, 2) for _ in range(4)) for _ in range(k))
            joint = lambda r, f: phase*word(full, join(r, f))
            raw = lambda r: word(form, r)
            adjusted = lambda r: joint(r, r)
            check("decoupling", joint(rows, scale(0, rows)) == raw(rows))
            check("correction", joint(rows, moving) == contact_sum(raw, rows, moving, aux))
            check("inversion", raw(rows) == contact_sum(adjusted, rows, rows, c))
            check("axial", variation(form, rows, y) == nu*raw(rows))
            check("onsite", variation(full, join(rows, rows), generator) == nu*word(full, join(rows, rows)))
            check_ward(full, join(rows, rows), mul(diag((2, 2, 3, 3)*2), generator))
            if k <= 4:
                for labels in itertools.combinations(range(4), k):
                    x = tuple(ident[j] for j in labels)
                    charge = sum(g[j][j] for j in labels)
                    check("selection", charge == nu or not adjusted(x))
                    if k == len(kernel(form, 4)):
                        check("minimal", raw(x) == adjusted(x))


if __name__ == "__main__":
    audit_guards()
    generic()
    physical_algebra()
    print(f"PASS {sum(COUNTS.values())} exact checks in {len(COUNTS)} groups.")
    print(dict(sorted(COUNTS.items())))
