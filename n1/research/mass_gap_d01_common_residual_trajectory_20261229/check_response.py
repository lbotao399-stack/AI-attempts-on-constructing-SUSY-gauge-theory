"""Check the two one-slot contractions, the cubic and the force, in field order."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random


counts = Counter()


def check(key, actual, expected):
    if actual != expected:
        raise ArithmeticError(key, actual, expected)
    counts[key] += 1


def clean(d):
    return {i: x for i, x in d.items() if x}


def combine(*weighted):
    value = defaultdict(F)
    for factor, table in weighted:
        for key, x in table.items():
            value[key] += factor*x
    return clean(value)


def basis_terms(a, i, j, s, pair):
    # For e^ηλ the two-field order is opposite to the source coefficient.
    # Triple and single field orders below use common exterior coordinates.
    data = defaultdict(F)
    letters = (a, i, j)
    if len(set(letters)) == 3:
        inv = (a > i)+(a > j)+(i > j)
        data[tuple(sorted(letters))] += (-1)**inv*s**3
    data[(j,)] -= s*pair[a][i]
    data[(i,)] += s*pair[a][j]
    data[(a,)] -= s*pair[i][j]
    return clean(data)


def check_row(n, skew, phase):
    # A = C (dD), A^T = -A, pair = C^(-1) for the unit source exponential.
    pair = [[0]*n for _ in range(n)]
    for j, sign in enumerate(phase):
        pair[2*j][2*j+1] = sign
        pair[2*j+1][2*j] = -sign
    derivative = [[sum(pair[i][k]*skew[k][j] for k in range(n)) for j in range(n)]
                  for i in range(n)]
    trace = sum(derivative[j][j] for j in range(n))
    entries = [(i, j, skew[i][j]) for i, j in product(range(n), repeat=2) if skew[i][j]]
    for root in range(n):
        # Keep the trace and the two open contractions separate.
        trace_row = {(root,): trace}
        open_row = {(j,): -2*derivative[root][j] for j in range(n)}
        linear = combine((1, trace_row), (1, open_row))
        cubic = defaultdict(F)
        for i, j, x in entries:
            if len({root, i, j}) == 3:
                pos = tuple(sorted((root, i, j)))
                cubic[pos] += x*(-1)**((root > i)+(root > j)+(i > j))
        cubic = clean(cubic)
        collision = combine(*[(x, basis_terms(root, i, j, F(1), pair)) for i, j, x in entries])
        check("linear", {k: v for k, v in collision.items() if len(k) == 1}, linear)
        check("cubic", {k: v for k, v in collision.items() if len(k) == 3}, cubic)
        if trace and clean(open_row) and cubic:
            counts["all_live"] += 1
        for s in (F(1), F(3, 5), F(9, 10), F(1, 17)):
            m = 1-s*s
            # Common coupling and divisor canceled. Differentiate A_m before contractions.
            raw = combine(*[(s*s*x, basis_terms(root, i, j, s, pair)) for i, j, x in entries])
            check("response", raw, combine((s**5, cubic), (s**3, linear)))
            change = combine((s*m*(2-m), cubic), (s*m, linear))
            old_force = {(root,): F(7*(root+1), 13)}
            gauge = combine((s, old_force), (1, raw))
            response = combine((-s, collision), (1, change))
            check("force", combine((1, gauge), (1, response)), combine((s, old_force)))


def defects():
    for m in (F(0), F(1, 17), F(5, 7)):
        for q in (F(2, 3), F(1), F(9999, 10000)):
            for r in (F(1), F(11, 7)):
                for index in range(7):
                    # Test the identities on every basis vector in the independent inputs.
                    f, a, t, j, s, df, da = [F(index == k) for k in range(7)]
                    b = f-a+r*j
                    bracket = j+t-(q*a-f)
                    c = (1-m)*s+1
                    am = c*a+da
                    bm = c*b+df-da
                    original = bm+c*((1-r)*j+t)
                    adjusted = original+(1-q)*am
                    check("ordinary", original, c*bracket+(q-1)*am+df-q*da)
                    check("adjusted", adjusted, c*bracket+df-q*da)


if __name__ == "__main__":
    rng = Random(305)
    for n in (4, 8, 12):
        for case in range(6):
            matrix = [[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(i+1, n):
                    matrix[i][j] = rng.randrange(-4, 5) if case else int(i ^ 1 == j)
                    matrix[j][i] = -matrix[i][j]
            check_row(n, matrix, [(-1)**k for k in range(n//2)])
    defects()
    if not counts["all_live"]:
        raise ArithmeticError("no simultaneous trace, open-kernel and cubic visits")
    print("PASS", dict(counts))
