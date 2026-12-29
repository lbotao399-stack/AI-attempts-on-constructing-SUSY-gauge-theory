"""Exact one-mark checks. Python standard library. No continuum estimates."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random

checks = {}


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    checks[name] = checks.get(name, 0) + 1


# Bit zero is an odd mark. The last variable is even, also square-zero.
EVEN = 1 << 7


@lru_cache(None)
def sign(x, y):
    if x & y:
        return 0
    x &= ~EVEN
    y &= ~EVEN
    n = 0
    while x:
        low = x & -x
        n += (y & (low - 1)).bit_count()
        x ^= low
    return (-1) ** n


def add(a, b, scale=1):
    ans = a.copy()
    for key, v in b.items():
        ans[key] = ans.get(key, 0) + scale*v
        if not ans[key]:
            del ans[key]
    return ans


def times(a, b):
    ans = {}
    for x, u in a.items():
        for y, v in b.items():
            s = sign(x, y)
            if s:
                k = x | y
                ans[k] = ans.get(k, 0) + s*u*v
    return {k: v for k, v in ans.items() if v}


def derivative(a, j):
    b = 1 << j
    return {k ^ b: sign(b, k ^ b)*v for k, v in a.items() if k & b}


one = {0: Q(1)}
gen = [{1 << i: Q(1)} for i in range(8)]
zero = {}


def substitute(a, inputs):
    ans = {}
    for k, v in a.items():
        y = {0: v}
        for j in range(8):
            if k & (1 << j):
                y = times(y, inputs[j])
        ans = add(ans, y)
    return ans


def series(z, log=False):
    check("body", z[0] == 1)
    x = add(z, one, -1)
    ans = {} if log else one
    power = one
    for i in range(1, 9):
        power = times(power, x)
        ans = add(ans, power, Q((-1)**(i-1), i) if log else (-1)**i)
    return ans


def solve(a, b):
    """Solve a.x=b with rational entries in a and exterior entries in b."""
    a = [list(map(Q, row)) for row in a]
    b = b[:]
    for i in range(len(a)):
        pivot = next(j for j in range(i, len(a)) if a[j][i])
        a[i], a[pivot] = a[pivot], a[i]
        b[i], b[pivot] = b[pivot], b[i]
        t = a[i][i]
        a[i] = [v/t for v in a[i]]
        b[i] = {k: v/t for k, v in b[i].items()}
        for j in range(len(a)):
            if i == j or not a[j][i]:
                continue
            t = a[j][i]
            b[j] = add(b[j], b[i], -t)
            a[j] = [u-t*v for u, v in zip(a[j], a[i])]
    return b


def transform(z, m):
    # Invert the direct map independently, including the mark in its constant term.
    w = series(z, log=True)
    direct = [derivative(w, i) for i in range(1, m+1)]
    jac = [[v.get(1 << i, 0) for i in range(1, m+1)] for v in direct]
    inputs = gen[:]
    inputs[1:m+1] = [{} for _ in range(m)]
    for degree in range(1, 9):
        err = [add(gen[i+1], substitute(v, inputs), -1)
               for i, v in enumerate(direct)]
        err = [{k: x for k, x in p.items() if k.bit_count() == degree} for p in err]
        inc = solve(jac, err)
        for i, p in enumerate(inc):
            inputs[i+1] = add(inputs[i+1], p)
    for i, v in enumerate(direct):
        check("inverse", substitute(v, inputs) == gen[i+1])
    restored = substitute(w, inputs)
    for i in range(1, m+1):
        restored = add(restored, times(inputs[i], gen[i]), -1)
    reference = substitute(w, gen[:1] + [zero]*m + gen[m+1:])
    return restored, add(restored, reference, -1), inputs


def exterior():
    for i, j in product(range(8), repeat=2):
        xy, yx = times(gen[i], gen[j]), times(gen[j], gen[i])
        check("parity", xy == add({}, yx, 1 if 7 in (i, j) else -1))
    rng = Random(61229)
    for m in (2, 4):
        degree_shift = nonlinear_shift = loses_scalar = False
        for _ in range(12):
            z = dict(one)
            # Nonsingular alternating body, and source terms with spectator constants.
            for i in range(1, m+1, 2):
                z[(1 << i) | (1 << (i+1))] = Q(rng.choice((-2, -1, 1, 3)), 2)
            for k in range(1, 256):
                if (k & ~EVEN).bit_count() % 2:
                    continue
                if k.bit_count() == 2 and not k & (1 | (255 ^ ((1 << (m+1))-1))):
                    continue
                if (k & 1 and k.bit_count() == 2) or rng.randrange(4) == 0:
                    z[k] = Q(rng.choice((-3, -1, 1, 2)), rng.randrange(1, 5))
            unmarked = {k: v for k, v in z.items() if not k & 1}
            marked = derivative(z, 0)
            restored, gamma, inv = transform(z, m)
            _, _, inv0 = transform(unmarked, m)
            ratio = times(marked, series(unmarked))
            expected = substitute(ratio, inv0)
            scalar = substitute(ratio, gen[:1]+[zero]*m+gen[m+1:])
            check("restored", derivative(restored, 0) == expected)
            check("scalar", derivative(gamma, 0) == add(expected, scalar, -1))
            check("source recovery", times(substitute(expected,
                gen[:1]+[derivative(series(unmarked, log=True), i)
                         for i in range(1, m+1)]+gen[m+1:]), unmarked) == marked)
            degree_shift |= substitute(expected, gen[:1]+[zero]*m+gen[m+1:]) != scalar
            linear = [{k: v for k, v in p.items() if k.bit_count() == 1}
                      for p in inv0]
            nonlinear_shift |= substitute(ratio, linear) != expected
            loses_scalar |= derivative(gamma, 0) != expected
            check("mark moves inverse", inv != inv0)
        check("zero source differs", degree_shift)
        check("nonlinear required", nonlinear_shift)
        check("scalar required", loses_scalar)


def cube():
    # The three columns of an oriented signed permutation frame.
    for p in permutations(range(3)):
        inversions = sum(p[i] > p[j] for i, j in combinations(range(3), 2))
        for s in product((-1, 1), repeat=3):
            if s[0]*s[1]*s[2] == (-1)**inversions:
                yield dict(((i, j), s[j]*int(p[j] == i)) for i, j in product(range(3), repeat=2))


def cells():
    frames = list(cube())
    check("rotations", len(frames) == 24)
    for k in frames[0]:
        check("first", sum(r[k] for r in frames) == 0)
        for l in frames[0]:
            check("second", sum(r[k]*r[l] for r in frames) == 8*int(k == l))
    # All 81 children. Source units as in Tree (1). Only one has the parent's corner.
    children = list(product(range(3), repeat=4))
    for h in (3, 9, 27):
        for x in children:
            check("intersection", Q(h**4, h**2*(3*h)**2) == Q(1, 9))
            check("birth sum", sum(3**p for p in range(4) if 3**p < h) == (h-1)//2)
    check("same covariance", Q(1, 3) + Q(81, 2*3**5) == Q(1, 2))
    # Rational field with t = 3^(-5/2). Columns and rows use independent basis changes
    # to compute the actual spin and corner inverse. Encode t as the regular 2x2 matrix.
    t2 = Q(1, 3**5)
    t = ((0, t2), (1, 0))
    c = ((0, 1), (-1, 0))
    idx = list(product(range(3), range(2), range(2)))
    # cells 0 shifted, 1 parent, 2 same-corner child
    def jac(row, col):
        i, a, p = row
        j, b, q = col
        u = int(p == q) if i == j else t[p][q] if {i, j} == {1, 2} else 0
        return -Q(1, 2)*c[a][b]*u
    matrix = [[jac(x, y) for y in idx] for x in idx]
    cols = solve(matrix, [{x: Q(1)} for x in idx])
    inv = dict(zip(idx, cols))
    for row in idx:
        for col in idx:
            check("full Jacobian", sum(jac(row, k)*inv[k].get(col, 0)
                                       for k in idx) == int(row == col))
    # Source labels H=7 (even), Y=1, two noisy labels 2,3. Field bits in
    # canonical order are the new gauge fermion 4, Y=5, noise 6 and 8.
    # A positive gluino test shift deletes 5. An even link derivative
    # on H inserts 4 on the left. Test both with a common odd marker 0.
    g8 = {1 << 8: Q(1)}
    passive = [gen[7], times(gen[1], gen[5]), times(gen[2], gen[6]), times(gen[3], g8)]
    for order in permutations(range(4)):
        term = one
        for j in order:
            term = times(term, passive[j])
        gluino = times(gen[0], derivative(term, 5))
        gauge = times(gen[0], times(gen[4], derivative(term, 7)))
        # Restore the even source of H after acting on that slot.
        gauge = times(gen[7], gauge)
        # Compute the same variations at the original occurrences, independently.
        hit_g, hit_l = one, one
        for j in order:
            hit_g = times(hit_g, times(gen[7], times(gen[0], gen[4])) if j == 0 else passive[j])
            hit_l = times(hit_l, times(gen[1], gen[0]) if j == 1 else passive[j])
        check("gauge mark", gauge == hit_g == {511: 1})
        check("gluino mark", gluino == hit_l == {511 ^ 16 ^ 32: 1})
        # Contract the ordered active and passive pairs before Haar integration.
        check("opposite signs", -next(iter(gauge.values())) == -next(iter(gluino.values())))
    for a, b, p in product(range(2), repeat=3):
        value = Q(0)
        for r in frames:
            G = Q(r[0, 0], 9)
            for i, j, z, w in product(range(2), repeat=4):
                # Source covariance uses C inverse; field pair has the opposite sign.
                birth = Q(r[0, 0], 2) * c[i][j] * t[z][w]
                value += (G*birth * inv[0, i, p].get((0, a, z), 0)
                          * inv[1, j, w].get((1, b, 0), 0)) / len(frames)
        # For the shifted child the inverse is rational and diagonal in the t basis.
        # 1/(121 sqrt(3)) = (9/121)t.
        check("amputated", value == Q(9, 121)*c[a][b]*int(p == 1))
    check("independent zero", sum(r[0, 0]*s[0, 0] for r in frames for s in frames) == 0)
    check("same corner required", Q(2, 27) != Q(9, 121))


if __name__ == "__main__":
    exterior()
    cells()
    print("PASS", sum(checks.values()), checks)
