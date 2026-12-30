"""Closed words with 2k ghosts for SU(N): the steps of the proof of Theorem J in exponents.md, section 4.

    python3 -I -B check_ghosts.py --jobs 12           # a minute

1. Exact, on random rational points: the operators D_j come from the charge D itself, formula (3) of localization.md.
2. Exact: the operators E_r = Z^(-1) B satisfy [E_r, p_s] = delta_rs, because Z = (a Vandermonde matrix)(a triangular matrix).
3. Modulo a prime: the number of polynomials g(q_I; q_J; c) that are killed by all B_j is the coefficient of t^b in (5).
"""
import argparse
import random
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from itertools import combinations, permutations

P = 2**61-1


def ok(value, what):
    if not value:
        raise SystemExit("FAIL "+what)
    print("PASS", what, flush=True)


# ---- 1. the charge on theta_I ---------------------------------------------------------------------------------------------
def solve(a, b):
    """Solution of the square system a x = b."""
    n = len(a)
    m = [list(r)+[y] for r, y in zip(a, b)]
    for i in range(n):
        p = next(r for r in range(i, n) if m[r][i])
        m[i], m[p] = m[p], m[i]
        m[i] = [x/m[i][i] for x in m[i]]
        for r in range(n):
            if r != i and m[r][i]:
                m[r] = [x-m[r][i]*y for x, y in zip(m[r], m[i])]
    return [r[n] for r in m]


def wedge(a, b):
    out = Counter()
    for u, x in a.items():
        for v, y in b.items():
            if not set(u) & set(v):
                w = u+v
                out[tuple(sorted(w))] += (-1)**sum(w[i] > w[j] for j in range(len(w)) for i in range(j))*x*y
    return Counter({k: v for k, v in out.items() if v})


def add(*parts):
    out = Counter()
    for f, a in parts:
        for k, v in a.items():
            out[k] += f*v
    return Counter({k: v for k, v in out.items() if v})


def charge_test(n, k, seed):
    """D(sum X_I theta_I) = sum over I and j not in I of (D_j X)_I tau_j theta_I, for random values of X_I and of its derivatives.

    The point is given by rational critical points. The roots x_a of lambda are not rational, so the test uses only quantities that are
    symmetric in them: everything is written in the coordinates w_i = lambda(q_i), in which the flat metric is diagonal with
    entries h_i^2 = -1/(w_i lambda''(q_i)), and the product has the idempotents w_i d/dw_i. The charge is then
        D gamma = gamma_1 o gamma_2,    D beta = -(beta_1 o gamma_2 - beta_2 o gamma_1),
    with derivatives taken by the connection of the metric.
    """
    rng = random.Random(seed)
    l = n-1
    q = [Q(x) for x in rng.sample(range(-9, 10), l)]
    second = [n*product(q[i]-q[j] for j in range(l) if j != i) for i in range(l)]
    c = Q(rng.randrange(40, 60), 7)
    value = [integral(q, n, x)+c for x in q]
    g = [-1/(value[i]*second[i]) for i in range(l)]                                  # metric
    a = [[0 if i == j else 1/((q[i]-q[j])**2*second[j]) for j in range(l)] for i in range(l)]     # A_ij = d_j log h_i
    diag = [-(1/value[i]+third(q, i, second))/2 for i in range(l)]                      # d_i log h_i
    dlog = [[diag[i] if i == j else a[i][j] for j in range(l)] for i in range(l)]
    # Christoffel symbols of a diagonal metric
    gamma = [[[Q(0)]*l for _ in range(l)] for _ in range(l)]
    for i in range(l):
        for j in range(l):
            gamma[i][i][j] = gamma[i][j][i] = dlog[i][j]
            if i != j:
                gamma[i][j][j] = -g[j]*dlog[j][i]/g[i]
    # letters: components of gamma_1, gamma_2 (first derivatives of the ghost) and of its second derivatives, in the coordinates w
    first = [[Counter({((s, i),): Q(1)}) for i in range(l)] for s in (0, 1)]
    double = {(s, t): [Counter({((2+s+t, i),): Q(1)}) for i in range(l)] for s in (0, 1) for t in (0, 1)}
    slope = [[Q(rng.randrange(-5, 6)) for _ in range(l)] for _ in (0, 1)]              # d_1 w, d_2 w

    def circle(u, v):
        return [Counter({k: x/value[i] for k, x in wedge(u[i], v[i]).items()}) for i in range(l)]

    # covariant derivative of the vector gamma_1 o gamma_2 = sum_i w_i^(-1) gamma_1^i gamma_2^i d_i
    both = circle(first[0], first[1])
    moved = []
    for s in (0, 1):
        row = []
        for i in range(l):
            parts = [(1/value[i], wedge(double[s, 0][i], first[1][i])), (1/value[i], wedge(first[0][i], double[s, 1][i]))]
            # plain derivative of the components: d(gamma_t^i) = (second derivative)^i - Gamma d w gamma_t
            for j in range(l):
                for m in range(l):
                    f = -gamma[i][j][m]*slope[s][j]/value[i]
                    parts += [(f, wedge(first[0][m], first[1][i])), (f, wedge(first[0][i], first[1][m]))]
                    parts.append((gamma[i][j][m]*slope[s][j], both[m]))
            parts.append((-slope[s][i]/value[i], both[i]))
            row.append(add(*parts))
        moved.append(row)                                                              # the vector D gamma_s, covariant
    shift = [add((-slope[0][i]/value[i], first[1][i]), (slope[1][i]/value[i], first[0][i])) for i in range(l)]       # D w_i
    # D of the components gamma_s^i = (D gamma_s)^i - Gamma^i_jm (D w_j) gamma_s^m
    change = [[add((1, moved[s][i]), *[(-gamma[i][j][m], wedge(shift[j], first[s][m])) for j in range(l) for m in range(l)])
               for i in range(l)] for s in (0, 1)]
    theta = [add((g[i], wedge(first[0][i], first[1][i]))) for i in range(l)]
    dtheta = []
    for i in range(l):
        dg = add(*[(2*g[i]*dlog[i][j], shift[j]) for j in range(l)])
        dtheta.append(add((1, wedge(dg, wedge(first[0][i], first[1][i]))), (g[i], wedge(change[0][i], first[1][i])),
                          (-g[i], wedge(first[0][i], change[1][i]))))
    sets = list(combinations(range(l), k))
    x = {s: Q(rng.randrange(-20, 20)) for s in sets}
    dx = {s: [Q(rng.randrange(-20, 20)) for _ in range(l)] for s in sets}

    def monomial(s):
        out = Counter({(): Q(1)})
        for i in s:
            out = wedge(out, theta[i])
        return out

    left, right = [], []
    for s in sets:
        left += [(dx[s][j], wedge(shift[j], monomial(s))) for j in range(l)]
        left += [(x[s], wedge(dtheta[i], monomial([m for m in s if m != i]))) for i in s]
        for j in range(l):
            if j not in s:
                f = dx[s][j]-sum(a[i][j]*(x[tuple(sorted(set(s)-{i} | {j}))]-x[s]) for i in s)
                right.append((f, wedge(shift[j], monomial(s))))
    left, right = add(*left), add(*right)
    return bool(right) and not add((1, left), (-1, right))


def product(factors):
    out = Q(1)
    for x in factors:
        out *= x
    return out


def integral(q, n, x):
    """Integral of n prod (y - q_i) from 0 to x."""
    c = [Q(n)]
    for r in q:
        c = [(c[i] if i < len(c) else 0)*1 for i in range(len(c))]
        c = [(-r*c[0])]+[c[i-1]-r*c[i] for i in range(1, len(c))]+[c[-1]]
    return sum(a*x**(i+1)/(i+1) for i, a in enumerate(c))


def third(q, i, second):
    """d log lambda''(q_i) / d w_i: the variation of lambda is lambda'/((x-q_i) lambda''(q_i))."""
    l = len(q)
    # lambda'/lambda''(q_i) = (x-q_i)(1 + s1 (x-q_i) + s2 (x-q_i)^2 + ...),  s1, s2 elementary symmetric in 1/(q_i-q_j)
    r = [1/(q[i]-q[j]) for j in range(l) if j != i]
    s1, s2 = sum(r), sum(a*b for a, b in combinations(r, 2))
    # (delta lambda)'' = 2 s2, and q_i moves by -(delta lambda)'/lambda'' = -s1/lambda''; lambda''' = 2 s1 lambda''
    return (2*s2-2*s1*s1)/second[i]


# ---- 2. Z -----------------------------------------------------------------------------------------------------------------
def triangular(l, m, seed):
    """nabla_j p_r is -r times a polynomial in q_j of degree r-2 with leading coefficient l-r+1 and coefficients in the p_s."""
    rng = random.Random(seed)
    q = [Q(rng.randrange(-30, 30)) for _ in range(l)]
    p = [sum(x**s for x in q) for s in range(m+2)]
    for j in range(l):
        for r in range(2, m+2):
            direct = sum(Q(r)*(q[i]**(r-1)-q[j]**(r-1))/(q[j]-q[i]) for i in range(l) if q[i] != q[j]) if len(set(q)) == l else None
            if direct is None:
                return triangular(l, m, seed+1000)
            formula = -r*((l-r+1)*q[j]**(r-2)+sum(p[s]*q[j]**(r-2-s) for s in range(1, r-1)))
            if direct != formula or l-r+1 <= 0:
                return False
    return True


# ---- 3. the number of solutions -------------------------------------------------------------------------------------------
def partitions(n, k, largest=None):
    if not k:
        if not n:
            yield ()
        return
    for a in range(min(n, n if largest is None else largest), -1, -1):
        for rest in partitions(n-a, k-1, a):
            yield (a,)+rest


def solutions(task):
    """Dimension of the space of g(q_I; q_J; c) of degree b, symmetric in I and in J, translation invariant, with B_j g = 0."""
    n, k, b = task
    l, m = n-1, n-1-k
    basis = []
    for e in range(b//n+1):
        for a in range(b-n*e+1):
            for x in partitions(a, k):
                for y in partitions(b-n*e-a, m):
                    basis.append((e, [u+v for u in set(permutations(x)) for v in set(permutations(y))]))
    rng, pivots, size = random.Random(1000*n+100*k+b), {}, len(basis)
    for _ in range(size+10):
        q, c = [rng.randrange(P) for _ in range(l)], rng.randrange(P)
        power = [[pow(x, i, P) for i in range(b+1)] for x in q]
        mean = sum(q)*pow(l, -1, P) % P

        def value(e, at):
            out = 1
            for i, x in enumerate(e):
                out = out*at[i][x] % P
            return out

        def slope(e, i):
            return e[i]*value(e[:i]+(e[i]-1,)+e[i+1:], power) if e[i] else 0

        shift, rows = [], [[], []]
        j = l-1
        if m:
            inverse = [pow(q[j]-q[i], -1, P) for i in range(l-1)]
            up = n
            for i in range(l-1):
                up = up*(mean-q[i]) % P                                               # nabla_j c
        for e, orbit in basis:
            d = [sum(slope(u, i) for u in orbit) % P for i in range(l)]
            ce = pow(c, e, P)
            rows[0].append(sum(d)*ce % P)
            if m:
                here = sum(value(u, power) for u in orbit)
                total = sum((d[i]-d[j])*inverse[i] for i in range(l-1))*ce
                total += e*pow(c, e-1, P)*up*here if e else 0
                for i in range(k):
                    at = list(power)
                    at[i], at[j] = at[j], at[i]
                    total -= (sum(value(u, at) for u in orbit)-here)*inverse[i]*inverse[i]*ce
                rows[1].append(total % P)
        for row in rows:
            for column in sorted(pivots):
                if row and row[column]:
                    f = row[column]
                    row = [(x-f*y) % P for x, y in zip(row, pivots[column])]
            column = next((i for i, x in enumerate(row) if x), None)
            if column is not None:
                f = pow(row[column], -1, P)
                pivots[column] = [x*f % P for x in row]
    return task, size-len(pivots)


def expected(n, k, b):
    c = [1]+[0]*b
    for i in list(range(1, k+1))+[n]:
        for a in range(i, b+1):
            c[a] += c[a-i]
    return c[b]-(c[b-n+k] if b >= n-k else 0)


CASES = [(3, 1, 7), (3, 2, 7), (4, 1, 6), (4, 2, 8), (4, 3, 7), (5, 1, 6), (5, 2, 7), (5, 3, 7), (6, 2, 6), (6, 3, 6), (6, 4, 6)]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=12)
    args = parser.parse_args()
    ok(all(charge_test(n, k, s) for n in (3, 4, 5) for k in range(1, n-1) for s in range(3)),
       "the charge on sum X_I theta_I gives the operators D_j, SU(3) to SU(5), at random points")
    ok(all(triangular(l, m, s) for l in range(2, 9) for m in range(1, l) for s in range(3)), "Z is a Vandermonde matrix times a triangular one")
    tasks = sorted(((n, k, b) for n, k, top in CASES for b in range(top+1)), key=lambda t: -t[2]*10-t[0])
    with ProcessPoolExecutor(args.jobs) as pool:
        found = dict(pool.map(solutions, tasks))
    for n, k, top in CASES:
        got = [found[n, k, b] for b in range(top+1)]
        ok(got == [expected(n, k, b) for b in range(top+1)], f"SU({n}), {2*k} ghosts: {got} closed words for b = 0, ..., {top}, as in (5)")
    print("PASS all")


if __name__ == "__main__":
    main()
