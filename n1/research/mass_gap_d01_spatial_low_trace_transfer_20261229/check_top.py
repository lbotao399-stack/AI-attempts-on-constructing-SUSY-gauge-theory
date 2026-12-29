"""Integer paired minors and rational tests of the measured response."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random


def ensure(ok, why):
    if not ok:
        raise ValueError(why)


def det(A):
    if not A:
        return 1
    a = [list(row) for row in A]
    sign, divisor = 1, 1
    for k in range(len(a)-1):
        if not a[k][k]:
            i = next((u for u in range(k+1, len(a)) if a[u][k]), None)
            if i is None:
                return 0
            a[k], a[i] = a[i], a[k]
            sign *= -1
        pivot = a[k][k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                numerator = a[i][j]*pivot - a[i][k]*a[k][j]
                if isinstance(numerator, int) and isinstance(divisor, int):
                    a[i][j], rem = divmod(numerator, divisor)
                    ensure(rem == 0, "inexact Bareiss division")
                else:
                    a[i][j] = Q(numerator, divisor)
        divisor = pivot
    return sign*a[-1][-1]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def columns(a):
    return list(zip(*a, strict=True))


def paired_frame(N, r, rng):
    a = [[int(i == j) for j in range(2*r)] for i in range(2*N)]
    L = 1
    for _ in range(2*N):
        i, j = rng.sample(range(N), 2)
        # Spin rotation by a quarter turn on one pair, followed by
        # a simultaneous rational plane rotation on the two spins.
        a[2*i], a[2*i+1] = a[2*i+1], [-v for v in a[2*i]]
        b = [[5*v for v in row] for row in a]
        for t in (0, 1):
            x, y = a[2*i+t], a[2*j+t]
            b[2*i+t] = [3*u-4*v for u, v in zip(x, y)]
            b[2*j+t] = [4*u+3*v for u, v in zip(x, y)]
        L *= 25
        a = b
    for i, u in enumerate(columns(a)):
        for j, v in enumerate(columns(a)):
            ensure(dot(u, v) == (L if i == j else 0), "paired frame")
    return a, L


def top():
    rng = Random(465011)
    counts = [0]*5
    for N in range(2, 6):
        for r in range(1, min(3, N)+1):
            U, L = paired_frame(N, r, rng)
            mu = {}
            for I in combinations(range(N), r):
                y = det([U[2*i+k] for i in I for k in (0, 1)])
                ensure(y >= 0, "paired orientation")
                mu[I] = y
            ensure(sum(mu.values()) == L**r, "complete normalization")

            for I in combinations(range(2*N), 2*r):
                v = det([U[i] for i in I])
                total = 0
                for S in combinations(I, r):
                    J = tuple(i//2 for i in S)
                    K = tuple(i//2 for i in I if i not in S)
                    total += mu.get(J, 0)*mu.get(K, 0)
                ensure(v*v <= total, ("half minors", I))
                counts[0] += 1
                counts[1] += int(0 < v*v < total)

            C = columns(U)
            for h in range(2*r+1):
                for missing in combinations(range(2*r), h):
                    raw = [[rng.randrange(-5, 6) for _ in range(2*N)] for _ in range(2*r-h)]
                    A = [[dot(x, v) for v in C] for x in raw]
                    small = det([[a for j, a in enumerate(row) if j not in missing] for row in A])
                    full = A + [[dot(C[i], v) for v in C] for i in missing]
                    ensure(abs(det(full)) == L**h*abs(small), ("dual rows", missing))
                    counts[2] += 1

            for _ in range(15):
                tests = [[rng.randrange(-2, 3) for _ in range(2*N)] for _ in range(2*r)]
                A = [[dot(x, v) for v in C] for x in tests]
                p, q = A[0][1], -A[0][0]
                if p == q == 0:
                    p = 1
                W = [[p*row[0]+q*row[1], -q*row[0]+p*row[1], *row[2:]] for row in A]
                ensure(W[0][0] == 0 and det(W) == (p*p+q*q)*det(A), "blind pair")
                value = sum(row[0]*det(W[:i]+[[1]+[0]*(2*r-1)]+W[i+1:])
                            for i, row in enumerate(W) if i)
                ensure(value == det(W), "one replacement")
                counts[3] += 1
                counts[4] += int(value != 0)
    return counts


def reflect(n, rng):
    v = [rng.randint(1, 4) for _ in range(n)]
    return [[int(i == j) - Q(2*a*b, dot(v, v)) for j, b in enumerate(v)]
            for i, a in enumerate(v)]


def times(x, s):
    return [s*t for t in x]


def response():
    rng = Random(631129)
    count = charged = inverse = 0
    for kp, km, r in product(range(3), repeat=3):
        m, n = kp+r, km+r
        if not m or not n:
            continue
        for _ in range(24):
            left, right = reflect(m, rng), reflect(n, rng)
            sp = sorted((Q(rng.randint(1, 4), 4) for _ in range(m)), reverse=True)
            sm = sorted((Q(rng.randint(1, 4), 4) for _ in range(n)), reverse=True)
            f = [Q(rng.randint(-6, 6), 3) for _ in range(m)]
            z = [Q(rng.randint(4, 35)) for _ in range(r)]
            M = prod(z)**2
            Dp, Dm = prod(sp)**2, prod(sm)**2
            Rp, Rm = prod(sp[:-1])**2, prod(sm[:-1])**2
            J = 1/sm[-2] if n > 1 else 1
            ensure(Rm*J**2 == prod(sm[:-2])**2, "two minus lines")
            inverse += int(J > 1)
            # The last right measurement is a microscopic low pair.
            # Its high interaction with the marked row is zero.
            sm1 = [*sm[:-1], Q(1)]
            V = [times(x, s) for x, s in zip(right, sm1)]
            high = [Q(rng.randint(-2, 2), 9) for _ in range(n-1)] + [Q(0)]
            hrot = [dot([t/s for t, s in zip(high, sm1)], w) for w in columns(right)]
            correction = [Q(0)]*kp + [b/t for b, t in zip(hrot[km:], z)]
            price = J*sum(map(abs, high))*max((1/t for t in z), default=0)
            ensure(dot(correction, correction) <= price**2, "error norm")
            observed = []
            for i in range(m):
                U = [f if j == i else times(u, s) for j, (u, s) in enumerate(zip(left, sp))]
                B = []
                for j, x in enumerate(U):
                    row = [sum(a*b*t for a, b, t in zip(x[kp:], v[km:], z)) +
                           (high[k] if j == i else 0) for k, v in enumerate(V)]
                    B.append([*row, *x[:kp]])
                B += [[*c, *([0]*kp)] for c in columns(V)[:km]]
                value = det(B)**2
                U[i] = [a+b for a, b in zip(f, correction)]
                ensure(value == M*Rm*det(U)**2, ("border", m, n, i))
                a = abs(dot(f, left[i]))
                ensure(value >= M*Rm*Dp/(sp[i]**2)*max(a-price, 0)**2, "paired loss")
                observed.append(value)
                charged += int(price > 0 and value > 0)
                count += 1
            ensure(M*Dp*Rm*dot(f, f) <= 2*sum(observed)+2*m*M*Dp*Rm*price**2,
                   "all projections")
            ensure((M*Rp*Dm)*(M*Dp*Rm) ==
                   (M*(prod(sp)*prod(sp[:-1]))*(prod(sm)*prod(sm[:-1])))**2,
                   "opposite square")
    ensure(inverse and charged, "missing ill-conditioned tests")
    return count, charged, inverse


if __name__ == "__main__":
    dual, strict, fill, pivot, nonzero = top()
    n, moved, costs = response()
    print(f"PASS {dual} dual minors ({strict} positive strict), {fill} completions, "
          f"{pivot} pivots ({nonzero} nonzero), {n} response borders "
          f"({moved} nonzero at positive error price), {costs} inverse costs above one")
