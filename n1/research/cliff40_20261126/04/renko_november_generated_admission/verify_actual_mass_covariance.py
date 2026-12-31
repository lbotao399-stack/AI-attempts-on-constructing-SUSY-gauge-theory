"""Exact finite controls for actual_mass_covariance_reduction.md.

These rational matrix/probability fixtures check algebra, not a Haar integral
or spatial clustering in the physical tagged law.
"""
from fractions import Fraction as F
from itertools import permutations
from collections import Counter

counts = Counter()


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def add(a, b):
    return [[x + y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def scale(t, a):
    return [[t * x for x in row] for row in a]


def sub(a, b):
    return add(a, scale(-1, b))


def mul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), F(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def power(a, n):
    out = eye(len(a))
    for _ in range(n):
        out = mul(out, a)
    return out


def transpose(a):
    return [list(row) for row in zip(*a)]


def inverse(a):
    n = len(a)
    out = [row[:] + unit for row, unit in zip(a, eye(n))]
    for j in range(n):
        pivot = next(i for i in range(j, n) if out[i][j])
        out[j], out[pivot] = out[pivot], out[j]
        factor = out[j][j]
        out[j] = [x / factor for x in out[j]]
        for i in range(n):
            if i != j:
                factor = out[i][j]
                out[i] = [x - factor * y for x, y in zip(out[i], out[j])]
    return [row[n:] for row in out]


def positive_definite(a):
    assert a == transpose(a)
    a = [r[:] for r in a]
    for j in range(len(a)):
        assert a[j][j] > 0
        for i in range(j + 1, len(a)):
            for k in range(j + 1, len(a)):
                a[i][k] -= a[i][j] * a[j][k] / a[j][j]


def mean(p, x):
    return sum((w * v for w, v in zip(p, x)), F(0))


def covariance(p, x, y):
    return mean(p, [a * b for a, b in zip(x, y)]) - mean(p, x) * mean(p, y)


def poly_add(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, F(0)) + v
    return {k: v for k, v in out.items() if v}


def poly_mul(a, b):
    out = {}
    for (i, j), v in a.items():
        for (k, ell), w in b.items():
            if i + j + k + ell <= 2:
                key = i + k, j + ell
                out[key] = out.get(key, F(0)) + v * w
    return {k: v for k, v in out.items() if v}


def shifted_det(a, y, z):
    n = len(a)
    entries = [[{(0, 0): a[i][j]} for j in range(n)] for i in range(n)]
    entries[y][y] = poly_add(entries[y][y], {(1, 0): F(1)})
    entries[z][z] = poly_add(entries[z][z], {(0, 1): F(1)})
    out = {}
    for perm in permutations(range(n)):
        sign = (-1) ** sum(perm[i] > perm[j] for i in range(n) for j in range(i+1, n))
        term = {(0, 0): F(sign)}
        for i, j in enumerate(perm):
            term = poly_mul(term, entries[i][j])
        out = poly_add(out, term)
    return out


def fixture(seed, n=3):
    return [[F(3 + (seed + i) % 3) if i == j
             else F(((seed + 3*i + 5*j) % 7)-3, 20)
             for j in range(n)] for i in range(n)]


# Nonnormal matrix telescope, resolvent tail, and real-domain contraction.
alpha, q = F(1, 100), F(199, 200)
for seed in range(1, 25):
    a, a0 = fixture(seed), fixture(seed + 29)
    ident, zero = eye(3), scale(0, eye(3))
    t, t0 = sub(ident, scale(alpha, a)), sub(ident, scale(alpha, a0))
    r, r0 = inverse(a), inverse(a0)
    positive_definite(sub(scale(F(1, 2), add(a, transpose(a))), ident))
    positive_definite(sub(scale(q*q, ident), mul(transpose(t), t)))
    counts["exact contraction fixtures"] += 1
    partial, partial0 = zero, zero
    for n in range(10):
        partial = add(partial, scale(alpha, power(t, n)))
        partial0 = add(partial0, scale(alpha, power(t0, n)))
        assert sub(r, partial) == mul(power(t, n+1), r)
        assert sub(r0, partial0) == mul(power(t0, n+1), r0)
        telescoped = zero
        for j in range(n):
            telescoped = add(telescoped, mul(mul(power(t, j), sub(t, t0)),
                                              power(t0, n-1-j)))
        assert sub(power(t, n), power(t0, n)) == telescoped
        counts["nonnormal telescope and tail cases"] += 1

# Scalar infinite-tail identity checked through its exact geometric remainder.
for q in (F(1, 3), F(3, 4), F(99, 100), 1-F(1, 108)**2/200):
    for n in range(50):
        h = q**n * (1+n*(1-q))
        hnext = q**(n+1) * (1+(n+1)*(1-q))
        assert 0 < h <= 1
        assert h-hnext == (n+1)*(1-q)**2*q**n
        end = n+7
        finite = sum((k*q**(k-1) for k in range(n+1, end+1)), F(0))
        remainder = q**end*(1+end*(1-q))/(1-q)**2
        assert finite+remainder == h/(1-q)**2
        assert 8*h+16*h*h <= 24*h
        counts["tail series and envelope cases"] += 1

# Mass Pfaffian controls: six duplicated symplectic pairs per site produce
# Pf(CM)/Pf(C)=det(D)^6 and rank P_y=12. D need not be symmetric.
p = [F(1, 7), F(2, 7), F(4, 7)]
for seed in range(1, 17):
    matrices = [fixture(seed + offset) for offset in (0, 7, 19)]
    resolvents = [inverse(a) for a in matrices]
    for y in range(3):
        for z in range(3):
            moments = []
            for a in matrices:
                det = shifted_det(a, y, z)
                base = det[(0, 0)]
                ratio = {k: v/base for k, v in det.items()}
                full = {(0, 0): F(1)}
                for _ in range(6):
                    full = poly_mul(full, ratio)
                moments.append(full)
            total = {}
            for w, poly in zip(p, moments):
                total = poly_add(total, {k: w*v for k, v in poly.items()})
            ay = [6*r[y][y] for r in resolvents]
            az = [6*r[z][z] for r in resolvents]
            exchange = mean(p, [6*r[y][z]*r[z][y] for r in resolvents])
            hessian = total.get((1, 1), F(0))-total[(1, 0)]*total[(0, 1)]
            assert total[(1, 0)] == mean(p, ay)
            assert hessian == covariance(p, ay, az)-exchange
            if y == z:
                assert hessian == 2*total[(2, 0)]-total[(1, 0)]**2
            double = sum((p[i]*p[j]*(ay[i]-ay[j])*(az[i]-az[j])
                          for i in range(3) for j in range(3)), F(0))/2
            assert double == covariance(p, ay, az)
            counts["mass Hessian contact and double-copy cases"] += 1

# The covariance comparison inequality without square-root rounding:
# |C(A,B)-C(A-E,B-F)| <= 2ae+e^2 when Var A,B<=a^2, Var E,F<=e^2.
for seed in range(1, 81):
    a = [F(((seed+3*i) % 11)-5, 7) for i in range(3)]
    b = [F(((2*seed+5*i) % 13)-6, 7) for i in range(3)]
    e = [F(((seed+2*i) % 5)-2, 28) for i in range(3)]
    f = [F(((seed+4*i) % 7)-3, 28) for i in range(3)]
    a_bound, e_bound = F(1), F(1, 8)
    assert covariance(p, a, a) <= a_bound*a_bound
    assert covariance(p, b, b) <= a_bound*a_bound
    assert covariance(p, e, e) <= e_bound*e_bound
    assert covariance(p, f, f) <= e_bound*e_bound
    err = abs(covariance(p, a, b)-covariance(p, [x-y for x,y in zip(a,e)],
                                                        [x-y for x,y in zip(b,f)]))
    assert err <= 2*a_bound*e_bound+e_bound*e_bound
    counts["centered covariance comparison cases"] += 1

# Periodic-distance separation and the uniform shell upper bound on 4-tori.
for r in range(1001):
    n = max(0, r//4-1)
    assert F(n) >= F(r, 4)-2
    if r >= 4:
        assert 2*(n+1) <= F(r, 2)
    counts["distance truncation cases"] += 1
for periods in ((4,4,4,4), (5,6,7,8), (9,9,9,9)):
    shell = Counter({0: 1})
    for size in periods:
        one = Counter(min(j, size-j) for j in range(size))
        joined = Counter()
        for r, nr in shell.items():
            for s, ns in one.items():
                joined[max(r, s)] += nr*ns
        shell = joined
    for r, size in shell.items():
        assert size <= (2*r+1)**4
        counts["four-dimensional periodic shell cases"] += 1

for key, value in sorted(counts.items()):
    print(f"PASS {key}: {value}")
print(f"PASS total: {sum(counts.values())}")
print("Scope: exact finite algebra and counting only; no physical-law sampling, clustering, or Lean.")
