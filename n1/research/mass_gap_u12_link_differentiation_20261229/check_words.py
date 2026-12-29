#!/usr/bin/env python3
"""Exact polynomial interpolation against the inserted spin and ordered contacts.

The exterior arrays are indexed by bit sets of occupied generators. This
finite algebra test has arbitrary skew Majorana matrices. It makes no
claim about their probability or realization on actual links.
"""
from functools import lru_cache
from itertools import combinations
from math import comb, lcm
from random import Random


def check(p, label):
    global assertions
    if not p:
        raise AssertionError(label)
    assertions += 1


def plus(*terms):
    out = {}
    for c, x in terms:
        if c:
            for i, v in x.items():
                out[i] = out.get(i, 0) + c*v
    return {i: v for i, v in out.items() if v}


def sign(x):
    return 1 - 2*(x.bit_count() & 1)


def front(v, a, create):
    out = {}
    for j, b in a.items():
        for i, d in enumerate(v):
            k = 1 << i
            if d and bool(j & k) != create:
                out[j ^ k] = out.get(j ^ k, 0) + b*d*sign(j & (k-1))
    return {i: z for i, z in out.items() if z}


def add(u, v, c=1):
    return tuple(x + c*y for x, y in zip(u, v, strict=True))


def times(u, M):
    return tuple(sum(x*y for x, y in zip(u, col, strict=True))
                 for col in zip(*M, strict=True))


def charge(v):
    # (v C)_j for two-by-two real skew blocks with C_01 = 1.
    return tuple(v[i ^ 1] * (1 if i & 1 else -1) for i in range(len(v)))


def pair(f, v):
    return sum(a*b for a, b in zip(f, charge(v), strict=True))


def entry(f, v, a):
    return plus((-1, front(v, a, True)), (1, front(charge(add(f, v)), a, False)))


@lru_cache(None)
def axes(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def spin(A, a):
    # A is the *derivative* of the Majorana matrix. Two ordered
    # occurrences of each skew pair remove the factor one half.
    e = axes(len(A))
    zero = (0,)*len(A)
    return plus(*((-A[i][j], entry(zero, e[i], entry(zero, e[j], a)))
                  for i, j in combinations(range(len(A)), 2)))


def action(f, v, b):
    def apply(l, a):
        @lru_cache(None)
        def p(t):
            if not t:
                return a
            i, r = t[0], t[1:]
            return plus((1, entry(f[i], v[i], p(r))),
                        *(((-1)**k*(pair(v[i], f[j])+b[i][j]), p(r[:k]+r[k+1:]))
                          for k, j in enumerate(r)))
        return p(l)
    return apply


def insert(f, v, b, df, dv, db, dA, l, a, wrong=None):
    # delta Z = C^{-1} delta A, with C^{-1} = -C.
    transport = [times(tuple(-k for k in charge(x)), dA) for x in f]
    T = action(f, v, b)
    parts = []
    for size in (1, 2):
        for indices in combinations(range(len(l)), size):
            ids = tuple(l[i] for i in range(len(l)) if i not in indices)
            crosses = sum(sum(j not in indices for j in range(i+1, len(l))) for i in indices)
            i = l[indices[0]]
            if size == 1:
                q = dv[i] if wrong == "drift" else add(dv[i], transport[i])
                y = entry(df[i], q, a)
            else:
                j = l[indices[1]]
                c = (pair(df[i], v[j]) - pair(df[j], v[i]) + db[i][j]
                     - pair(transport[i], f[j]))
                if wrong == "old pair":
                    c = pair(dv[i], f[j]) + pair(v[i], df[j]) + db[i][j]
                if wrong == "birth":
                    c -= db[i][j]
                y = plus((c, a))
            parts.append((1 if wrong == "sign" else (-1)**crosses, T(ids, y)))
    return plus(*parts)


@lru_cache(None)
def auxiliary(n, mask):
    """All contractions of the original contact change on an increasing blade."""
    if not mask:
        return {0: 1}
    k = mask & -mask
    i = k.bit_length()-1
    u = axes(n)[i]
    rest = mask ^ k
    return plus((1, front(u, auxiliary(n, rest), True)),
                *((z, auxiliary(n, s)) for s, z in front(charge(u), {rest: 1}, False).items()))


def gaussian(A):
    n = len(A)

    @lru_cache(None)
    def pf(bits):
        if not bits:
            return 1
        k = bits & -bits
        i = k.bit_length()-1
        r = bits ^ k
        return sum(sign(r & ((1 << j)-1))*A[i][j]*pf(r ^ (1 << j))
                   for j in range(i+1, n) if (r >> j) & 1)

    @lru_cache(None)
    def blade(mask):
        # Move the input generators to the front, in increasing order.
        parity = sum((i - (mask & ((1 << i)-1)).bit_count()) for i in range(n)
                     if mask >> i & 1)
        return (-1)**parity * pf(((1 << n)-1) ^ mask)

    def read(a):
        # Only even grades survive, so the tilt (-i)^k is integral.
        return sum(v*d*(-1)**(s.bit_count()//2)*blade(s)
                   for mask, v in a.items() if mask.bit_count() % 2 == 0
                   for s, d in auxiliary(n, mask).items())
    return read


def derivative(F, degree):
    """Integer numerator and positive denominator, exact through degree 2r."""
    r = (degree+1)//2
    d = lcm(*range(1, r+1))
    y = sum((-1)**(i+1)*comb(2*r, r-i)*(d//i)*(F(i)-F(-i)) for i in range(1, r+1))
    return y, d*comb(2*r, r)


def skew(rng, n):
    a = [tuple(rng.randint(-2, 2) for _ in range(n)) for _ in range(n)]
    return tuple(tuple(a[i][j]-a[j][i] for j in range(n)) for i in range(n))


def mix(a, b, t):
    return tuple(add(x, y, t) for x, y in zip(a, b, strict=True))


def run():
    rng = Random(352603)
    wrong = {k: 0 for k in ("drift", "old pair", "birth", "sign", "spin", "density")}
    singular = repeated = live = nonzero = 0
    for degree in range(1, 18):
        v, d = derivative(lambda t: t**degree, degree)
        check(v == (d if degree == 1 else 0), "interpolation weights")
    for n in (2, 4, 6):
        slots = 5
        for batch in range(12):
            A, dA = skew(rng, n), skew(rng, n)
            if batch % 3 == 0:
                A = tuple(tuple(z if i*j else 0 for j, z in enumerate(row))
                          for i, row in enumerate(A))
            f, v, df, dv = (tuple(tuple(rng.randint(-1, 1) for _ in range(n))
                                 for _ in range(slots)) for _ in range(4))
            b, db = skew(rng, slots), skew(rng, slots)
            if batch % 4 == 2:
                # Equal rows at distinct incidences. Birth labels stay independent.
                v = (v[1],)+v[1:]
            g, dg = (0, 0) if batch == 11 else (2, -3)
            W = gaussian(A)
            is_singular = W({0: 1}) == 0
            T = action(f, v, b)
            for mask in range(1 << n):
                a = {mask: 1}
                p, q = derivative(lambda t: gaussian(mix(A, dA, t))(a), n//2)
                check(p == q*W(spin(dA, a)), "undivided response on a blade")
            for l in ((), (0,), (2, 4), (0, 1, 3), (2, 1, 2), (1, 1),
                      (0, 1, 2, 3), (0, 4, 1, 3, 2), (3, 1, 3, 1)):
                a, da = ({i: rng.randint(-2, 2) for i in range(1 << n)} for _ in range(2))
                rev = (-1)**(len(l)*(len(l)-1)//2)
                X = T(l, a)
                L = T(l, plus((1, da), (1, spin(dA, a))))
                Y = insert(f, v, b, df, dv, db, dA, l, a)
                G = plus((1, L), (1, Y))
                value = rev*(dg*W(X)+g*W(G))

                @lru_cache(None)
                def direct(t):
                    return action(mix(f, df, t), mix(v, dv, t), mix(b, db, t))(
                        l, plus((1, a), (t, da)))

                def physical(t):
                    return rev*(g+t*dg+3*t*t)*gaussian(mix(A, dA, t))(direct(t))

                p, q = derivative(physical, len(l)+1+n//2+2)
                check(p == q*value, "moving exterior word, spin and contact")
                # Check the full vector independently of the Gaussian functional.
                target = plus((1, G), (-1, spin(dA, X)))
                for mask in range(1 << n):
                    p, q = derivative(lambda t: direct(t).get(mask, 0), len(l)+1)
                    check(p == q*target.get(mask, 0), "all exterior coordinates")
                if len(set(l)) != len(l):
                    repeated += 1
                    check(X == {} and G == {}, "repeated occurrence")
                if value:
                    nonzero += 1
                    singular += int(is_singular)
                    live += int(not is_singular)
                for error in wrong:
                    if error == "spin":
                        altered = W(plus((1, T(l, da)), (1, Y)))
                    elif error == "density":
                        wrong[error] += int(dg*W(X) != 0)
                        continue
                    else:
                        altered = W(plus((1, L), (1, insert(f, v, b, df, dv, db, dA, l, a, error))))
                    wrong[error] += int(g*(altered-W(G)) != 0)
    check(min(wrong.values()) > 0, "sensitive to all sign and omission controls")
    check(singular > 0 and live > 0 and repeated > 0, "exercise both ranks and collisions")
    print("PASS", assertions, "exact checks,", nonzero, "nonzero derivatives,",
          singular, "at zero vacuum,", repeated, "repeated lists")
    print("Detected altered formulas", wrong)


if __name__ == "__main__":
    assertions = 0
    run()
