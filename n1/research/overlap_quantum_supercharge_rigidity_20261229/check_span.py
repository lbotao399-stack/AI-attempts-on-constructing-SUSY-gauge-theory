#!/usr/bin/env python3
"""Products of k bilinears against the closed words of Theorem J (exponents.md, section 4).

1. The eigenvalue of the bilinear O_F, F = [x^-1] lambda^s with s = (b+1)/N, at the critical
   point q_i is -s [x^-1] lambda^s/(x-q_i)^2.  Tested against the Hessian of F modulo p.
2. The products of k bilinears are evaluated at random points modulo p of the locus
   lambda = x^N + (degree <= k-1).  Their rank is a lower bound for the rank over Q, because all
   coefficients are p-integral, and Theorem J is an upper bound.  Equality is a proof in that degree.
   With --ordered the products are not symmetrized; the bound is then the dimension of
   C[c, q_1..q_k]/(h_{N-k}) in that degree.
3. The relations (9) between the products are tested at the same points.
Standard library only.
"""
import argparse, itertools, random, sys
from concurrent.futures import ProcessPoolExecutor

P = 9241                       # P - 1 = 840*11, so that k = 2 has all its points for N <= 9
MORE = 40                      # points beyond the expected rank; for k = 2 every branch needs enough
INV = [0, 1] + [0]*(P-2)
for _i in range(2, P):
    INV[_i] = (P - P//_i)*INV[P % _i] % P


def power(a, s, n):
    """(1 + a_1 y + ...)^s modulo y^{n+1}; a maps exponents to coefficients."""
    f = [1] + [0]*n
    for r in range(1, n+1):
        f[r] = sum((s*e - (r-e))*c*f[r-e] for e, c in a.items() if e <= r) % P*INV[r] % P
    return f


def eigenvalue(N, a, q, b):
    """[x^-1] lambda^((b+1)/N)/(x-q)^2, divided by b+1."""
    f = power(a, (b+1)*INV[N] % P, b)
    v, pw = 0, 1
    for m in range(b+1):
        v += (m+1)*pw*f[b-m]
        pw = pw*q % P
    return v*INV[b+1] % P


def rank(rows):
    piv = {}
    for row in rows:
        row = [x % P for x in row]
        for c, r in piv.items():
            if row[c]:
                f = row[c]
                row = [(x-f*y) % P for x, y in zip(row, r)]
        c = next((i for i, x in enumerate(row) if x), None)
        if c is not None:
            f = pow(row[c], -1, P)
            piv[c] = [x*f % P for x in row]
    return len(piv)


def poly(roots):
    a = [1]                    # descending
    for r in roots:
        a = [(x - r*y) % P for x, y in zip(a+[0], [0]+a)]
    return a


def value(a, x):
    v = 0
    for c in a:
        v = (v*x + c) % P
    return v


def hessian_case(args):
    """Compare P Hess(F) f_i with the formula, f_i = (1/(q_i-beta_a))_a."""
    N, bmax, seed = args
    rng = random.Random(seed)
    while True:
        beta = [rng.randrange(P) for _ in range(N-1)]
        beta.append(-sum(beta) % P)
        lam = poly(beta)
        d = [(N-i)*c % P for i, c in enumerate(lam[:-1])]
        qs = [x for x in range(P) if value(d, x) == 0]
        if len(set(beta)) == N and len(qs) == N-1 and not set(qs) & set(beta):
            break
    coef = {i: c for i, c in enumerate(lam) if i and c}
    for b in range(bmax+1):
        s = (b+1)*INV[N] % P
        f = power(coef, s, b)
        # [x^-1] lambda^s/((x-u)(x-v)) = sum_n f_{b-n} h_n(u,v)
        def res(u, v):
            t, h, pw = 0, 0, 1
            for n in range(b+1):
                h = (h*u + pw) % P if n else 1
                pw = pw*v % P
                t += f[b-n]*h
            return t % P
        H = [[(s*s*res(u, v) if i != j else s*(s-1)*res(u, u)) % P
              for j, v in enumerate(beta)] for i, u in enumerate(beta)]
        for q in qs:
            psi = [pow(q-x, -1, P) for x in beta]
            y = [sum(m*z for m, z in zip(r, psi)) % P for r in H]
            mean = sum(y)*INV[N] % P
            e = -s*(b+1)*eigenvalue(N, coef, q, b) % P
            if any((yi - mean - e*z) % P for yi, z in zip(y, psi)):
                return False
            if (b+1) % N == 0 and e:
                return False
    return True


def point(N, k, rng):
    """q_1..q_k and c_0..c_{k-1} with lambda'(q_i) = 0."""
    while True:
        qs = [rng.randrange(1, P) for _ in range(k-1)]
        h = [1] + [0]*(N-k)
        for q in qs:
            for i in range(1, N-k+1):
                h[i] = (h[i] + q*h[i-1]) % P
        r = [x for x in range(1, P) if x not in qs and value(h, x) == 0]
        if len(set(qs)) == k-1 and r:
            break
    qs.append(rng.choice(r))
    A = [[j*pow(q, j-1, P) % P for j in range(1, k)] + [-N*pow(q, N-1, P) % P] for q in qs[:-1]]
    n = k-1
    for a in range(n):
        t = next(i for i in range(a, n) if A[i][a])
        A[a], A[t] = A[t], A[a]
        z = pow(A[a][a], -1, P)
        A[a] = [x*z % P for x in A[a]]
        for i in range(n):
            if i != a and A[i][a]:
                f = A[i][a]
                A[i] = [(x-f*y) % P for x, y in zip(A[i], A[a])]
    c = [rng.randrange(P)] + [A[i][n] for i in range(n)]
    for q in qs:
        assert (N*pow(q, N-1, P) + sum(j*c[j]*pow(q, j-1, P) for j in range(1, k))) % P == 0
    rng.shuffle(qs)
    return qs, {N-j: x for j, x in enumerate(c)}


def series(num, den, d):
    s = [1] + [0]*d
    for e in num:
        for i in range(d, e-1, -1):
            s[i] -= s[i-e]
    for e in den:
        for i in range(e, d+1):
            s[i] += s[i-e]
    return s


def multisets(parts, k, total):
    if k == 0:
        if total == 0:
            yield ()
        return
    for i, b in enumerate(parts):
        if b*k > total:
            break
        for rest in multisets(parts[i:], k-1, total-b):
            yield (b,) + rest


def span_case(args):
    N, k, dmax, ordered = args
    rng = random.Random(1000*N + k)
    G = series([N-k], [N] + ([1]*k if ordered else list(range(1, k+1))), dmax)
    X = []
    for _ in range(max(G) + MORE):
        qs, a = point(N, k, rng)
        X.append([[eigenvalue(N, a, q, b) for q in qs] for b in range(dmax+1)])
    parts = [b for b in range(dmax+1) if (b+1) % N]
    for total in range(N-k, dmax+1, N):          # the relations (9)
        for x in X[:20]:
            t = [1] + [0]*total
            for i in range(k):
                t = [sum(t[e]*x[d-e][i] for e in range(d+1)) % P for d in range(total+1)]
            if t[total]:
                return False, G[-1], 0
    got, tried = [], []
    for d in range(dmax+1):
        rows = []
        for t in multisets(parts, k, d):
            perms = sorted(set(itertools.permutations(t)))
            vals = []
            for s in perms:
                v = []
                for x in X[:G[d]+MORE]:
                    z = 1
                    for i, b in enumerate(s):
                        z = z*x[b][i] % P
                    v.append(z)
                vals.append(v)
            rows += vals if ordered else [[sum(c) % P for c in zip(*vals)]]
        got.append(rank(rows))
        tried.append(len(rows))
    return got == G, G[-1], tried[-1]


SYM = [(3, 2, 30), (4, 2, 30), (4, 3, 24), (5, 2, 30), (5, 3, 24), (5, 4, 20), (6, 2, 30), (6, 3, 24),
       (6, 4, 20), (6, 5, 16), (7, 2, 30), (7, 3, 22), (7, 4, 18), (7, 5, 16), (7, 6, 14), (8, 2, 30),
       (8, 3, 22), (8, 4, 18), (8, 5, 16)]
ORD = [(3, 2, 24), (4, 2, 24), (4, 3, 14), (5, 2, 24), (5, 3, 14), (5, 4, 9), (6, 2, 24), (6, 3, 14),
       (6, 4, 9), (7, 2, 24), (7, 3, 14)]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--ordered", action="store_true", help="only the products without symmetrization")
    ap.add_argument("--case", type=int, nargs=3, metavar=("N", "k", "b"), help="one case up to degree b")
    o = ap.parse_args()
    ok = True
    cases = [tuple(o.case)] if o.case else ORD if o.ordered else SYM
    with ProcessPoolExecutor(o.jobs) as ex:
        if not o.case and not o.ordered:
            hs = [(3, 14, 1), (3, 14, 2), (4, 14, 3), (4, 14, 4), (5, 14, 5)]
            for h, r in zip(hs, ex.map(hessian_case, hs)):
                ok &= r
                print("PASS" if r else "FAIL", f"eigenvalue formula against the Hessian, SU({h[0]}), b <= {h[1]}")
        for (N, k, d), (r, g, n) in zip(cases, ex.map(span_case, [c+(o.ordered,) for c in cases])):
            ok &= r
            print("PASS" if r else "FAIL", f"SU({N}), k = {k}, b <= {d}: products span; at b = {d}: "
                  f"{n} products, dimension {g}", flush=True)
    print("PASS all" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
