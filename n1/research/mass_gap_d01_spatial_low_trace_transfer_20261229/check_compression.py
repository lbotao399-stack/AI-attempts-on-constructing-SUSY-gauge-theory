"""Rational profile compression and high-edge cancellation at singular rank."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod
from random import Random


def ensure(ok, why):
    if not ok:
        raise ValueError(why)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def eye(n, j):
    return tuple(int(i == j) for i in range(n))


def reflection(v):
    return [tuple(int(i == j) - Q(2*a*b, dot(v, v)) for j, b in enumerate(v))
            for i, a in enumerate(v)]


def scale(x, a):
    return tuple(a*y for y in x)


def projection(x, v):
    return scale(v, Q(dot(x, v), dot(v, v)))


def det(A):
    if not A:
        return 1
    return sum((-1)**i * v * det([row[:i]+row[i+1:] for row in A[1:]])
               for i, v in enumerate(A[0]) if v)


def orthogonalize(vectors):
    # Real orthogonalization in the one-spin factor. Use the same
    # change of basis on the partner factor and keep squared norms.
    basis = []
    for v in vectors:
        for b in basis:
            v = tuple(a-c for a, c in zip(v, projection(v, b)))
        if any(v):
            basis.append(v)
    return basis


class Draw:
    def __init__(self, kp, km, r):
        self.k = {1: kp, -1: km}
        self.basis = {1: reflection((1, 2, -1, 2)), -1: reflection((-2, 1, 1, 1))}
        self.r = r
        self.prices = (Q(5), Q(4), Q(39, 10))
        self.legs = tuple((sign, j) for sign in (1, -1) for j in range(self.k[sign]))

    def low(self, s):
        return self.basis[s][:self.k[s]+self.r]

    def positive(self, s):
        return self.basis[s][self.k[s]:self.k[s]+len(self.prices)]

    @lru_cache(None)
    def split(self, row):
        s, v, _ = row
        return tuple(dot(v, p) for p in self.positive(s))

    def edge(self, x, y, mode):
        if x[0] == y[0]:
            return 0
        L = H = 0
        for i, (a, b, t) in enumerate(zip(self.split(x), self.split(y), self.prices)):
            if i < self.r:
                L += a*b*t
            else:
                H += a*b*t
        if mode == "full":
            return L + H
        if mode == "star":
            return L + (H if x[2] or y[2] else 0)
        if mode == "low":
            return L
        if mode == "remove":
            return 0 if x[2] or y[2] else -H
        if isinstance(mode, Q) and mode > 0:
            return L + H * prod(1/mode if z[2] else mode for z in (x, y))
        raise ValueError(mode)

    def mass(self, roster, mode):
        p = [x for x in roster if x[0] == 1]
        m = [x for x in roster if x[0] == -1]
        kp, km = self.k[1], self.k[-1]
        if len(p) - kp != len(m) - km:
            return 0
        block = [[self.edge(x, y, mode) for y in m] +
                 [dot(x[1], v) for v in self.basis[1][:kp]] for x in p]
        block += [[dot(v, y[1]) for y in m] + [0]*kp for v in self.basis[-1][:km]]
        return det(block)**2

    def profiles(self, sign, root, mark, compressed):
        def D(v):
            return tuple(a*b for a, b in zip(v, root, strict=True))
        if not compressed:
            return [(Q(1), (sign, D(eye(4, j)), False)) for j in range(4)]
        vectors = list(self.low(sign))
        if mark and sign != mark[0][0]:
            coeff = self.split(mark[0])
            column = tuple(sum(z * c * v[j] for i, (z, c, v) in
                               enumerate(zip(self.prices, coeff, self.positive(sign))) if i >= self.r)
                           for j in range(4))
            vectors.append(column)
        return [(1/Q(dot(v, v)), (sign, D(v), False)) for v in orthogonalize(map(D, vectors))]

    def trace(self, signs, roots, mark, compressed, mode):
        lists = [self.profiles(s, D, mark, compressed) for s, D in zip(signs, roots)]
        total = 0
        for items in product(*lists):
            roster = mark + [r for _, r in items]
            total += prod(w for w, _ in items) * self.mass(roster, mode)
        return total


def traces():
    rng = Random(1557399)
    n = effective = smaller = 0
    for kp, km, r in product(range(2), range(2), range(4)):
        d = Draw(kp, km, r)
        for m in range(2):
            labels = [1]*(kp + m) + [-1]*(km + m)
            for si in (0, 1, -1):
                signs = labels[:]
                if si and si not in signs:
                    continue
                if si:
                    signs.remove(si)
                mark = [(si, (2, -1, 0, 1), True)] if si else []
                for _ in range(3):
                    roots = [tuple(Q(rng.randrange(3), 2) for _ in range(4)) for s in signs]
                    mode = "star" if si else "low"
                    exact = d.trace(signs, roots, mark, False, mode)
                    restricted = d.trace(signs, roots, mark, True, mode)
                    ensure(exact == restricted, ("trace", kp, km, r, signs, exact, restricted))
                    full = d.trace(signs, roots, mark, False, "full")
                    selected = d.trace(signs, roots, mark, True, "full")
                    ensure(0 <= selected <= full, ("dominance", selected, full))
                    n += 1
                    effective += int(exact > 0)
                    smaller += int(selected < full)
    ensure(effective and smaller, "empty trace tests")
    return n, effective, smaller


def word_checks(d, rows):
    n = len(rows)
    tags = tuple((i, spin) for i in range(n) for spin in range(2))
    legs = tuple((n+i, spin) for i in range(len(d.legs)) for spin in range(2))

    @lru_cache(None)
    def edge(x, y, mode):
        i, u = x
        j, v = y
        if u != v or i >= n:
            return 0
        a = rows[i]
        if j >= n:
            s, col = d.legs[j-n]
            if mode == "remove" or a[0] != s:
                return 0
            return dot(a[1], d.basis[s][col])
        return a[0] * d.edge(a, rows[j], mode)

    @lru_cache(None)
    def pf(seq, mode):
        if not seq:
            return 1
        if len(seq) % 2:
            return 0
        t = 0
        for j, y in enumerate(seq[1:], 1):
            value = edge(seq[0], y, mode)
            if value:
                t += (-1)**(j-1) * value * pf(seq[1:j]+seq[j+1:], mode)
        return t

    def product_coefficient(seq):
        # Signed shuffle of the removed pairs and the full coefficient.
        # The complete compulsory columns always belong to the latter.
        acc = 0
        for mask in range(1 << len(seq)):
            if mask.bit_count() % 2:
                continue
            left = tuple(z for k, z in enumerate(seq) if mask >> k & 1)
            val = pf(left, "remove")
            if val:
                right = tuple(z for k, z in enumerate(seq) if not (mask >> k & 1))
                cross = sum(k for k in range(len(seq)) if mask >> k & 1)
                cross -= len(left)*(len(left)-1)//2
                acc += (-1)**cross * val * pf(right+legs, "full")
        return acc

    @lru_cache(None)
    def complete(mask, mode):
        roster = [x for j, x in enumerate(rows) if mask >> j & 1]
        return d.mass(roster, mode)

    whole = 2**n-1
    for mode in ("full", "star", "low"):
        ensure(abs(pf(tags+legs, mode)) == complete(whole, mode), ("paired", mode))
    nwords = both = 0
    for states in product(range(3), repeat=n):
        D = sum(1 << i for i, s in enumerate(states) if s == 2)
        S = sum(1 << i for i, s in enumerate(states) if s == 1)
        slots = [i for i, s in enumerate(states) if s == 1]
        total = 0
        for bits in range(1 << len(slots)):
            choice = {i: bits >> k & 1 for k, i in enumerate(slots)}
            seq = tuple((i, t) for i, t in tags if states[i] == 2 or choice.get(i) == t)
            value = pf(seq+legs, "star")
            total += value**2
            if bits == 0:
                raw = pf(seq+legs, "full")
                ensure(product_coefficient(seq) == value, ("high removal", states))
                both += int(raw != value and value != 0)
                nwords += 1
        right = sum(complete(D | J, "star") * complete(D | (S ^ J), "star")
                    for J in range(1 << n) if J & S == J)
        ensure(total == right, ("partial square", states, total, right))
    # Interpolate the star value as a polynomial in τ² at zero.
    value = 0
    for i in range(1, n+2):
        weight = prod(Q(j*j, j*j-i*i) for j in range(1, n+2) if i != j)
        value += weight * pf(tags+legs, Q(i))
    ensure(value == pf(tags+legs, "star"), "positive rescaling limit")
    return nwords, both


def exterior():
    rng = Random(702618)
    count = changed = 0
    for kp, km, r, mark in product(range(2), range(2), (0, 1, 2), (True, False)):
        signs = [1]*(1+kp)+[-1]*(1+km)
        if kp == km == 0:
            signs.extend((1, -1))
        rng.shuffle(signs)
        rows = [(s, tuple(rng.randint(-2, 2) for _ in range(4)), mark and i == 0)
                for i, s in enumerate(signs)]
        n, c = word_checks(Draw(kp, km, r), rows)
        count += n
        changed += c
    ensure(changed > 0, "unexercised high contractions")
    return count, changed


def cancellation():
    # The two left and right real rotations have opposite sines. The
    # full (0,0) mixed entry vanishes despite a large low (0,0) entry.
    for m in range(1, 101):
        cosine2 = Q(m*m, m*m+(m+1)**2)
        rate = Q((m+1)**2, m*m)
        low = cosine2*rate
        full = low - (1-cosine2)
        ensure(full == 0 and low > Q(1, 2) and rate > 1, "local cancellation")


if __name__ == "__main__":
    n, nz, strict = traces()
    w, c = exterior()
    cancellation()
    print(f"PASS {n} compressed traces ({nz} nonzero, {strict} strict payments), "
          f"{w} exterior coefficients ({c} changed and nonzero), 100 cancellations")
