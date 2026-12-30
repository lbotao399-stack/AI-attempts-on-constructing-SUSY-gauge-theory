"""Exact signed matchings, singular bordered determinants and local contacts."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
import runpy

base = Path(__file__).resolve().parents[1]/"mass_gap_u04_actual_ward_gram_20261230"/"check_gram.py"
if sha256(base.read_bytes()).hexdigest() != "e24618df5601cc9e5b4c87cb751f98b01b2a41e479afb341447b020c02a9a688":
    raise RuntimeError("different Gaussian integer checker")
m = runpy.run_path(str(base))
zero, one, imag = (m[k] for k in ("zero", "one", "imag"))
mul, plus, scale, total = (m[k] for k in ("mul", "plus", "scale", "total"))
matrix, skew, tr, multiply = (m[k] for k in ("matrix", "skew", "tr", "multiply"))
coefficient, border, det, norm2 = (m[k] for k in ("coefficient", "border", "det", "norm2"))
stats = Counter()


def test(name, ok):
    if not ok:
        raise AssertionError(name)
    stats[name] += 1


def charge(n):
    # Alternating two-spin blocks, C_{01} = -1. This is also
    # the actual spin ordering at a single fixed color.
    return [[scale((-1)**(i//2+i+1), one) if i ^ 1 == j else zero
             for j in range(n)] for i in range(n)]


def matched(A, C, rows):
    """Literal contact recursion, once per ordered occurrence."""
    J = multiply(multiply(rows, C), tr(rows))
    values = {}

    def recur(stay, rest):
        if not rest:
            if stay not in values:
                values[stay] = coefficient(A, [rows[i] for i in stay])
            return values[stay]
        first, *tail = rest
        ans = recur(stay+(first,), tail)
        for j, g in enumerate(tail):
            sub = recur(stay, tail[:j]+tail[j+1:])
            ans = plus(ans, scale((-1)**(1+j), mul(J[first][g], sub)))
        return ans

    return recur((), list(range(len(rows))))


def packet(A, C, rows):
    """Independent right-action packet with the imaginary multiplier."""
    from functools import lru_cache
    J = multiply(multiply(rows, C), tr(rows))

    @lru_cache(maxsize=None)
    def recur(rest):
        if not rest:
            return {(): one}
        f, tail = rest[0], rest[1:]
        ans = {s+(f,): mul(imag, v) for s, v in recur(tail).items()}
        for j, g in enumerate(tail):
            z = scale((-1)**(1+j), J[f][g])
            for s, v in recur(tail[:j]+tail[j+1:]).items():
                ans[s] = plus(ans.get(s, zero), mul(z, v))
        return ans

    return total(mul(z, coefficient(A, [rows[j] for j in s]))
                 for s, z in recur(tuple(range(len(rows)))).items())


def signed_tests():
    rng = Random(948035)
    for n, count in [(2, 16), (4, 20), (6, 12), (8, 3)]:
        C = charge(n)
        for trial in range(count):
            A = skew(rng, n, (0, 2, 1, n)[trial % 4])
            if trial == 2:
                A = C
            Z = [[scale(-1, z) for z in r] for r in multiply(C, A)]
            R = [[plus(z, (-int(i == j), 0)) for j, z in enumerate(row)] for i, row in enumerate(Z)]
            for k in range(min(n+3, 9)):
                F = matrix(rng, k, n)
                if trial == 1 and k > 1:
                    F[1] = F[0]
                z = matched(A, C, F)
                test("right order", packet(A, C, F) == z)
                test("border", mul(z, z) == det(border(A, multiply(F, R), F)))
                if k > 1:
                    test("swap", matched(A, C, [F[1], F[0], *F[2:]]) == scale(-1, z))
                if k % 2 or k > n or (A == C and k > 0):
                    test("zero", z == zero)
                if z != zero and det(A) == zero:
                    stats["saturation"] += 1
                if k and z != zero:
                    if z != coefficient(A, F):
                        stats["omitting contacts detected"] += 1
                    if matched(A, [[scale(-1, v) for v in r] for r in C], F) != z:
                        stats["wrong contact sign detected"] += 1
    for label in ("saturation", "omitting contacts detected", "wrong contact sign detected"):
        test("sensitivity", stats[label] > 8)


def stencil():
    # One perturbed positive mu link at the root. The four endpoints
    # x+e*mu+f*nu are distinct, and all other links are the identity.
    # In the two paths the sign product is e*f/4 for each endpoint.
    I = [[Q(i == j) for j in range(3)] for i in range(3)]
    for denom in (4096, 8192, 16384):
        u = Q(1, denom)
        a, b = (1-u*u)/(1+u*u), 2*u/(1+u*u)
        test("positive collar", 240**2*(2-2*a) < 1)
        c, s = a*a-b*b, 2*a*b
        rot = [[c, -s, Q(0)], [s, c, Q(0)], [Q(0), Q(0), Q(1)]]
        test("rotation", c*c+s*s == 1)
        raw, sym, traces = Q(0), Q(0), Q(0)
        for e, f in product((-1, 1), repeat=2):
            P, Q0 = (rot if e == 1 else I), I
            traces += sum(P[i][i] for i in range(3))
            for i, j in product(range(3), repeat=2):
                r, t = e*f*P[i][j]/4, e*f*Q0[i][j]/4
                raw += r*t
                sym += ((r+t)/2)**2
        test("ordered path trace", raw == traces/16)
        test("symmetrized path trace", sym == (24+2*traces)/64)
        test("ordered contact moved", raw < Q(3, 4))
        test("symmetrized contact moved", sym < Q(3, 4))


if __name__ == "__main__":
    signed_tests()
    stencil()
    print("PASS", sum(stats.values()), "exact tests and witnesses", dict(sorted(stats.items())))
