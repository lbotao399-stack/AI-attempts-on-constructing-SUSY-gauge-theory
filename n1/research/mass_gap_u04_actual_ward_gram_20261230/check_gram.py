"""Exact independent small matrices with Gaussian integer entries.

The coefficient routine multiplies exterior generators from the left
end of the word and then completes a matching. The independent
determinant routine uses fraction-free Gaussian elimination. No numerical
linear-algebra package is used here.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import factorial, prod
from random import Random

checks = Counter()
zero, one, imag = (0, 0), (1, 0), (0, 1)


def require(label, ok):
    if not ok:
        raise AssertionError(label)
    checks[label] += 1


def plus(z, w):
    return z[0]+w[0], z[1]+w[1]


def scale(a, z):
    return a*z[0], a*z[1]


def mul(z, w):
    x, y = z
    u, v = w
    return x*u-y*v, x*v+y*u


def norm2(z):
    return z[0]**2+z[1]**2


def total(items):
    answer = zero
    for z in items:
        answer = plus(answer, z)
    return answer


def tr(a):
    return list(map(list, zip(*a)))


def multiply(a, b):
    return [[total(mul(t, u) for t, u in zip(x, y, strict=True)) for y in tr(b)] for x in a]


def border(a, x, y):
    n, k = len(a), len(x)
    return [a[j]+[y[i][j] for i in range(k)] for j in range(n)]+[r+[zero]*k for r in x]


def append(state, row):
    result = {}
    for used, c in state.items():
        if c == zero:
            continue
        for j, z in enumerate(row):
            if used >> j & 1 or z == zero:
                continue
            target = used | (1 << j)
            term = scale((-1)**(used >> j).bit_count(), mul(c, z))
            result[target] = plus(result.get(target, zero), term)
    return result


def exact(z, w):
    u, v = mul(z, (w[0], -w[1]))
    d = norm2(w)
    if d == 0 or u % d or v % d:
        raise AssertionError("inexact Bareiss division")
    return u//d, v//d


def det(a):
    n = len(a)
    if any(len(row) != n for row in a):
        raise ValueError("nonsquare")
    b = [row[:] for row in a]
    pivot, sign = one, 1
    for j in range(n):
        k = next((i for i in range(j, n) if b[i][j] != zero), None)
        if k is None:
            return zero
        if k != j:
            b[j], b[k] = b[k], b[j]
            sign = -sign
        for r in range(j+1, n):
            for c in range(j+1, n):
                b[r][c] = exact(plus(mul(b[j][j], b[r][c]),
                                     scale(-1, mul(b[j][c], b[r][j]))), pivot)
        pivot = b[j][j]
    return scale(sign, pivot)


def coefficient(a, f):
    n = len(a)

    @lru_cache(maxsize=None)
    def pairs(left):
        if not left:
            return one
        return total(scale((-1)**(j-1), mul(a[left[0]][left[j]], pairs(left[1:j]+left[j+1:])))
                     for j in range(1, len(left)))

    state = {0: one}
    for v in f:
        state = append(state, v)
    result = zero
    for used, c in state.items():
        left = tuple(i for i in range(n) if not used >> i & 1)
        inversions = sum((used >> j).bit_count() for j in left)
        result = plus(result, scale((-1)**inversions, mul(c, pairs(left))))
    return result


def definition(a, f):
    n, k = len(a), len(f)
    if k > n or (n-k) % 2:
        return zero
    r = (n-k)//2
    answer = zero
    for pi in permutations(range(n)):
        inv = sum(pi[i] > pi[j] for i in range(n) for j in range(i+1, n))
        term = scale((-1)**inv, one)
        for i in range(k):
            term = mul(term, f[i][pi[i]])
        for j in range(k, n, 2):
            term = mul(term, a[pi[j]][pi[j+1]])
        answer = plus(answer, term)
    d = (2**r)*factorial(r)
    if any(c % d for c in answer):
        raise AssertionError("nonintegral top coefficient")
    return answer[0]//d, answer[1]//d


def matrix(rng, k, n):
    return [[(rng.randrange(-2, 3), rng.randrange(-2, 3)) for _ in range(n)] for _ in range(k)]


def skew(rng, n, null):
    a = matrix(rng, n, n)
    return [[plus(a[i][j], scale(-1, a[j][i])) if max(i, j) < n-null else zero
             for j in range(n)] for i in range(n)]


def gram_test():
    rng = Random(441258)
    for n, trials in [(2, 60), (4, 60), (6, 24), (8, 6)]:
        for sample in range(trials):
            a = skew(rng, n, (0, 1, 2, n)[sample % 4])
            vacuum = coefficient(a, [])
            require("vacuum square", mul(vacuum, vacuum) == det(a))
            for k in range(n+3):
                f = matrix(rng, k, n)
                if k > 1 and sample % 5 == 0:
                    f[0] = f[-1]
                w = coefficient(a, f)
                if n <= 4 or (n == 6 and sample < 3):
                    require("literal permutations", definition(a, f) == w)
                if k % 2 or k > n:
                    require("forbidden degree", w == zero)
                if vacuum == zero and w != zero:
                    checks["nonzero singular coefficient"] += 1
                require("ordered border", mul(w, w) == det(border(a, f, f)))
                g = multiply(f, a)
                v = coefficient(a, g)
                require("equation rows", mul(v, v) == mul(det(multiply(g, tr(f))), det(a)))
                if k >= 2 and w != zero:
                    require("permuted pair", coefficient(a, [f[1], f[0]]+f[2:]) == scale(-1, w))
                    check = border(a, f, [[(x, -y) for x, y in v] for v in f])
                    if det(check) != mul(w, w):
                        checks["adjoint substitution detected"] += 1
    require("singular exercised", checks["nonzero singular coefficient"] > 20)
    require("conjugation exercised", checks["adjoint substitution detected"] > 20)


def scaled_unitary(rng, n):
    """Every returned matrix divided by 5 is unitary."""
    p = rng.sample(range(n), n)
    result = [[zero for _ in range(n)] for _ in range(n)]
    for i in range(0, n, 2):
        phase = rng.choice([one, imag, scale(-1, one), scale(-1, imag)])
        result[i][p[i]], result[i][p[i+1]] = scale(3, phase), scale(4, phase)
        result[i+1][p[i]], result[i+1][p[i+1]] = (-4, 0), (3, 0)
    return result


def row_size(a):
    return prod(sum(norm2(z) for z in row) for row in a)


def comparison_test():
    rng = Random(53142)
    for n in (2, 4, 6):
        for trial in range(28):
            u = scaled_unitary(rng, n)
            v = scaled_unitary(rng, n)
            d = [rng.randrange(12) for _ in range(n)]
            if trial % 2 == 0:
                d[0] = 0
            a = multiply(u, [[scale(d[i], z) for z in row] for i, row in enumerate(v)])
            # Scaling U by rows would rotate the right singular basis.
            for q in (u, v):
                qh = [[(real, -im) for real, im in col] for col in tr(q)]
                require("scaled unitary", multiply(q, qh) ==
                        [[(25 if i == j else 0, 0) for j in range(n)] for i in range(n)])
            for k in range(n+1):
                x, y = matrix(rng, k, n), matrix(rng, k, n)
                value = norm2(det(border(a, x, y)))
                # The singular values are 25*d_i. A common column
                # scale costs a factor s^(n-k) in the determinant.
                require("mixed borders", value <= (25*max(d))**(2*(n-k))*row_size(x)*row_size(y))
                for t in (1, 3, 5, 8, 13):
                    clip = [max(s, t) for s in d]
                    require("clipped reference", value*(25*t)**(2*k) <=
                            prod(25*s for s in clip)**2*row_size(x)*row_size(y))
                    # Exact anisotropic bound. Clear all denominators
                    # before comparing the row lengths.
                    vh = [[(p, -q) for p, q in col] for col in tr(v)]
                    w = multiply(x, vh)
                    den = prod(clip)
                    scaled = [[scale(den//c, z) for c, z in zip(clip, row, strict=True)]
                              for row in w]
                    require("directional comparison", value*(125*den)**(2*k) <=
                            (25**n*den)**2*row_size(scaled)*row_size(y))
                if trial == 0 and k > 0 and value:
                    checks["vacuum-only comparison fails"] += 1
    require("vacuum control exercised", checks["vacuum-only comparison fails"] > 0)


if __name__ == "__main__":
    gram_test()
    comparison_test()
    print("PASS", sum(checks.values()), "assertions and witnesses", dict(sorted(checks.items())))
