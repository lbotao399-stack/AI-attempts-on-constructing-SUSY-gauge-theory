"""Products of k surviving bilinears against the closed words, types B, C and D. See classical.md.

    python3 -I -B check_span_bcd.py --jobs 16

1. The component of O_F at a critical point y_i is proportional to the residue of Lambda^s (y+y_i)/(y-y_i)^2 dx, y = x^2, at
   infinity, and at zero for the Pfaffian kind of D_n. Tested against the Hessian of F, modulo a prime.
2. The rank of the products at random points, against the number of closed words, (1) and (2). For k = 1 they agree. For k = 2 the
   products miss 1, 1, 2, 2, 3, 3, ... words of B_n at b = 4n-4 modulo 4n-2 and of C_n at b = 2n modulo 2n+2, and none of D_n.
   For k >= 3 the missing words are only printed. A rank modulo a prime can be too small, with a probability of order 1e-8 per case.
3. The number of closed words against the index, (4).
"""
import argparse
import itertools
import random
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from sys import path

path.insert(0, str(Path(__file__).resolve().parent))
from check_bcd import geometric, times_series  # noqa: E402

P = 2**31-1


def inv(x):
    return pow(x % P, P-2, P)


HALF = inv(2)


def rank(rows):
    rows, r = [[x % P for x in row] for row in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        f = inv(rows[r][c])
        for i in range(r+1, len(rows)):
            if rows[i][c]:
                g = rows[i][c]*f % P
                rows[i] = [(x-g*y) % P for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def power(a, s, last):
    """(1 + a[1] u + a[2] u^2 + ...)^s through u^last."""
    f = [1]+[0]*last
    for m in range(1, last+1):
        f[m] = sum((s*e-(m-e))*a[e]*f[m-e] for e in range(1, min(m, len(a)-1)+1)) % P*inv(m) % P
    return f


def coefficients(roots):
    a = [1]                                      # ascending
    for z in roots:
        a = [(x-z*y) % P for x, y in zip([0]+a, a+[0])]
    return a


def ordinary(a, half_r, n, m, y):
    """The bilinear with b = 2m; a = coefficients of Lambda_0, ascending, up to the factor -s."""
    s = (2*m+1)*inv(2*n+2*half_r)
    f = power(a[::-1], s, m)
    return sum((2*i+1)*pow(y, i, P)*f[m-i] for i in range(m+1)) % P


def pfaffian(a, n, j, y):
    """The bilinear with b = n-2+(2n-2)j, divided by the Pfaffian."""
    s, low = (2*j+1)*HALF, inv(a[0])
    f = power([x*low % P for x in a], s, j)
    return pow(a[0], j, P)*sum((2*i+1)*pow(inv(y), i+1, P)*f[j-i] for i in range(j+1)) % P


def point(kind, n, rng):
    """Critical points and Lambda_0."""
    half_r = {"B": -HALF, "C": 1, "D": -1}[kind] % P
    while True:
        y = [rng.randrange(1, P) for _ in range(n)]
        if kind == "D":                          # the sum of 1/y_i vanishes
            t = sum(inv(z) for z in y[1:]) % P
            if not t:
                continue
            y[0] = inv(-t)
        if len(set(y)) == n:
            break
    q = [x*(n+half_r) % P for x in coefficients(y)]
    a = [rng.randrange(P) if (j+half_r) % P == 0 else x*inv(j+half_r) % P for j, x in enumerate(q)]
    return y, a, half_r


def hessian(task):
    """P Hess(F) on the vector (beta_a/(y_i-beta_a^2))_a, with F the residue of Lambda^s, by differentiating Lambda_0."""
    kind, n, seed = task
    rng = random.Random(f"{task}")
    half_r = {"B": -HALF, "C": 1, "D": -1}[kind] % P
    while True:                                  # beta with a critical point modulo P: solve for beta_1^2 from a given y
        beta, y = [rng.randrange(1, P) for _ in range(n)], rng.randrange(1, P)
        t = (-half_r*inv(y)-sum(inv(y-b*b) for b in beta[1:])) % P
        if not t:
            continue
        square = (y-inv(t)) % P
        if pow(square, (P-1)//2, P) == 1:
            beta[0] = pow(square, (P+1)//4, P)
            break
    a, vector, good = coefficients([b*b % P for b in beta]), [b*inv(y-b*b) % P for b in beta], True

    def second(s, last, low):
        """Residue of Lambda^s times each second logarithmic derivative; low: expansion at zero."""
        if low:
            f = power([x*inv(a[0]) % P for x in a], s, last)
        else:
            f = power(a[::-1], s, last)

        def fraction(poles):                     # residue against 1/prod(y - p) times nothing else
            g = [1]+[0]*last
            for p in poles:
                z = inv(p) if low else p
                for i in range(1, last+1):
                    g[i] = (g[i]+z*g[i-1]) % P
                if low:
                    g = [-x*z % P for x in g]
            return g

        def residue(poles, shift):               # coefficient of y^shift' picked by the residue
            g, top = fraction(poles), last-shift
            return sum(f[i]*g[top-i] for i in range(top+1)) % P if top >= 0 else 0
        h = [[0]*n for _ in range(n)]
        for i, j in itertools.product(range(n), repeat=2):
            u, v = beta[i]*beta[i] % P, beta[j]*beta[j] % P
            if low:                              # Lambda^s ~ y^{-s}: the residue in x is the coefficient of y^{last}
                if i != j:
                    h[i][j] = 4*s*s*beta[i]*beta[j]*residue([u, v], 0) % P
                else:                            # s(s-1)(2b)^2/(y-u)^2 - 2s/(y-u)
                    h[i][j] = (4*s*(s-1)*u*residue([u, u], 0)-2*s*residue([u], 0)) % P
            elif i != j:
                h[i][j] = 4*s*s*beta[i]*beta[j]*residue([u, v], 1) % P
            else:
                h[i][j] = (4*s*(s-1)*u*residue([u, u], 1)-2*s*residue([u], 0)) % P
        return h

    def compare(h, value):
        return all((sum(x*z for x, z in zip(row, vector))-value*vector[i]) % P == 0 for i, row in enumerate(h))

    for m in range(7):
        s = (2*m+1)*inv(2*n+2*half_r)
        good &= compare(second(s, m, False), -2*s*ordinary(a, half_r, n, m, y))
    if kind == "D":
        for j in range(4):
            s = (2*j+1)*HALF
            good &= compare(second(s, j, True), -2*s*pfaffian(a, n, j, y)*inv(pow(a[0], j, P)))
    return good


def span(task):
    """Ranks of the products with b letters b: (even, odd) under the reflection of D_n."""
    kind, n, k, b = task
    even = [("o", m) for m in range(b//2+1)]
    odd = [("p", j) for j in range(b) if n-2+(2*n-2)*j <= b] if kind == "D" else []
    size = {x: 2*x[1] if x[0] == "o" else n-2+(2*n-2)*x[1] for x in even+odd}
    products = [t for t in itertools.combinations_with_replacement(even+odd, k) if sum(size[x] for x in t) == b]
    out = []
    for parity in (0, 1):
        mine = [t for t in products if sum(x[0] == "p" for x in t) % 2 == parity]
        rng, columns = random.Random(f"{task}"), []
        for _ in range(len(mine)+6 if mine else 0):
            y, a, half_r = point(kind, n, rng)
            table = {x: [ordinary(a, half_r, n, x[1], z) if x[0] == "o" else pfaffian(a, n, x[1], z) for z in y[:k]] for x in size}
            square, column = (-1)**n*a[0] % P, []  # the square of the Pfaffian
            for t in mine:
                total = 0
                for q in set(itertools.permutations(t)):
                    v = 1
                    for i, x in enumerate(q):
                        v = v*table[x][i] % P
                    total += v
                column.append(total*pow(square, sum(x[0] == "p" for x in t)//2, P) % P)
            columns.append(column)
        out.append(rank(columns) if mine else 0)
        out.append(len(mine))
    return out


def expected(kind, n, k, b):
    one = [1]+[0]*b
    for i in range(1, k+1):
        one = times_series(one, geometric(2*i, b), b)
    if kind != "D":
        return one[b], 0
    if k == n:
        return one[b], one[b-n] if b >= n else 0
    two = geometric(2*n-2, b)
    for i in range(1, k):
        two = times_series(two, geometric(2*i, b), b)
    return one[b], two[b-n+2] if b >= n-2 else 0


def index(kind, n, last):
    """Signed numbers of classes at p^w q^w, w <= last: the lattice sum (4), with exponents doubled to keep them integral."""
    if kind == "C":
        g, rho = 2*(n+1), [2*(n-a) for a in range(n)]
    else:
        g, rho = (2*n-1, [2*n-1-2*a for a in range(n)]) if kind == "B" else (2*n-2, [2*(n-1-a) for a in range(n)])
    table = {(0, 0): 1}
    for r in rho:
        new = {}
        for (e, parity), c in table.items():
            for m in range(-last-1, last+2):
                key = e+g*m*m+r*m, (parity+m) % 2 if kind != "C" else 0
                if key[0] <= 2*last+2*n*n:
                    new[key] = new.get(key, 0)+c
        table = new
    out = [0]*(last+1)
    for (e, parity), c in table.items():
        if parity == 0 and e <= 2*last:
            if e % 2:
                raise ValueError("odd exponent")
            out[e//2] += c
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=8)
    a = parser.parse_args()
    good = True
    top = {1: 40, 2: 40, 3: 20, 4: 16, 5: 14}
    cases = [(kind, n, k) for kind in "BCD" for n in range(2+(kind == "D"), 7) for k in range(1, min(n, 5)+1)]
    with ProcessPoolExecutor(a.jobs) as pool:
        tests = [(kind, n, seed) for kind in "BCD" for n in (3, 4, 5) for seed in range(3)]
        ok = all(pool.map(hessian, tests))
        good &= ok
        print("PASS" if ok else "FAIL", "the residue formulas against the Hessians, B, C, D with n = 3, 4, 5")
        tasks = [(*c, b) for c in cases for b in range(top[c[2]]+1)]
        ranks = dict(zip(tasks, pool.map(span, tasks, chunksize=4)))
        for c in cases:
            got = [ranks[(*c, b)] for b in range(top[c[2]]+1)]
            want = [expected(*c, b) for b in range(top[c[2]]+1)]
            missing = {b: (w[0]-g[0], w[1]-g[2]) for b, (g, w) in enumerate(zip(got, want)) if (g[0], g[2]) != w}
            right = all(min(m) >= 0 for m in missing.values())
            if c[2] == 1 or (c[2] == 2 and c[0] == "D"):
                right &= not missing
            elif c[2] == 2:
                first, step = (4*c[1]-4, 4*c[1]-2) if c[0] == "B" else (2*c[1], 2*c[1]+2)
                right &= missing == {b: (i//2+1, 0) for i, b in enumerate(range(first, top[2]+1, step))}
            good &= right
            shown = ", ".join(f"{b}: {m[0]}" + (f"+{m[1]}" if m[1] else "") for b, m in missing.items())
            print("PASS" if right else "FAIL", f"{c[0]}_{c[1]}, k = {c[2]}, b <= {top[c[2]]}:",
                  "missing words at b = "+shown if missing else "the products span", flush=True)
    for kind, ns in (("C", range(2, 6)), ("B", range(3, 6)), ("D", range(4, 7))):
        for n in ns:
            same = n+2 if kind == "C" else n
            words = [int(w == 0)+sum(sum(expected(kind, n, k, w-k)) for k in range(1, min(n, w)+1)) for w in range(same+2)]
            excess = [x-y for x, y in zip(words, index(kind, n, same+1))]
            right = excess == [0]*(same+1)+[-1]
            good &= right
            print("PASS" if right else "FAIL", f"{kind}_{n}: closed words minus index, w = 0, 1, ...: {excess}")
    print("PASS all" if good else "FAIL")
    return 0 if good else 1


if __name__ == "__main__":
    raise SystemExit(main())
