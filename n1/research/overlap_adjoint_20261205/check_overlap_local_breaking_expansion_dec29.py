#!/usr/bin/env python3
"""Finite checks for overlap_local_breaking_expansion_dec29.md.

Exact exterior-algebra tests of (3), the transport identity and the power count
behind (4)-(6), the parity rule (7) and the row identity (10).  The analytic
estimates are inputs and are not tested.
"""
import hashlib
import itertools
import math
import pathlib
import random
import re
import sys
from fractions import Fraction as Q

HERE = pathlib.Path(__file__).resolve().parent
NOTE = HERE / "overlap_local_breaking_expansion_dec29.md"
count = 0


def ok(condition, message):
    global count
    count += 1
    if not condition:
        raise SystemExit(f"FAIL: {message}")


def blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def pins():
    found = re.findall(r"\]\(([^)#]+\.md)\)[^\n]*\n?\s*\*\*([0-9a-f]{40})\*\*",
                       NOTE.read_text())
    ok(len(found) == 13, "number of pinned inputs")
    for name, digest in found:
        ok(blob((HERE / name).resolve()) == digest, f"pin {name}")
    return len(found)


# --- (3): exterior algebra, elements are {bitmask: coefficient} ---------------
def mul(a, b):
    out = {}
    for x, p in a.items():
        for y, q in b.items():
            if x & y:
                continue
            swaps, z = 0, x >> 1
            while z:
                swaps += bin(z & y).count("1")
                z >>= 1
            out[x | y] = out.get(x | y, 0) + (-p * q if swaps & 1 else p * q)
    return {k: v for k, v in out.items() if v}


def add(a, b, c=1):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + c * v
    return {k: v for k, v in out.items() if v}


def exp(e, top):
    out, term = {0: Q(1)}, {0: Q(1)}
    for n in range(1, top + 1):
        term = {k: v / n for k, v in mul(term, e).items()}
        out = add(out, term)
    return out


def sort_sign(seq):
    inv = sum(1 for i in range(len(seq)) for j in range(i) if seq[j] > seq[i])
    return -1 if inv & 1 else 1


def families(sets):
    """All sets of pairwise disjoint members."""
    if not sets:
        yield ()
        return
    head, rest = sets[0], sets[1:]
    yield from families(rest)
    for f in families([s for s in rest if not set(s) & set(head)]):
        yield (head,) + f


def expansion(rng, parity, rows, fields=5):
    """Test (3) for labels 0..n-1, of which the first `rows` are rows."""
    n = len(parity)
    pos, src = 0, []                     # sources stand in front of the fields
    for p in parity:                     # an even source is a product of two
        src.append(1 << pos if p else 3 << pos)
        pos += 1 if p else 2

    def element(p):
        return {m << pos: Q(rng.randint(-3, 3)) for m in range(1 << fields)
                if bin(m).count("1") % 2 == p and rng.random() < 0.5}

    def tee(a):
        out = {0: Q(1)}
        for i in a:
            out = mul(out, {src[i]: Q(1)})
        return out

    def order(a):                        # sources in front of the ordered fields
        b = sum(parity[i] for i in a)
        return -1 if b * (b - 1) // 2 & 1 else 1

    local = {(i,): element(parity[i]) for i in range(n)}
    for size in range(2, n + 1):
        for a in itertools.combinations(range(n), size):
            local[a] = element(sum(parity[i] for i in a) % 2)
    full, plain = {}, {}
    for a, v in local.items():
        term = {k: order(a) * c for k, c in mul(tee(a), v).items()}
        full = add(full, term)
        if len(a) == 1 or min(a) >= rows:
            plain = add(plain, term)
    full, plain = exp(full, n), exp(plain, n)

    def coefficient(z, a):
        mask, low = sum(src[i] for i in a), (1 << pos) - 1
        got = {k & ~low: v for k, v in z.items() if k & low == mask}
        head = tee(a)[mask]
        return {k: order(a) * v / head for k, v in got.items()}

    everything = tuple(range(n))
    left = coefficient(plain, tuple(range(rows, n)))
    for k in reversed(range(rows)):
        left = mul(local[(k,)], left)
    ok(left == coefficient(plain, everything), "literal product of the rows")

    mixed = [a for a in local if len(a) > 1 and min(a) < rows]
    right, unsigned, wrong = {}, {}, {}
    for fam in families(mixed):
        used = [i for a in fam for i in a]
        rest = tuple(i for i in everything if i not in used)
        value = coefficient(full, rest)
        for a in reversed(fam):
            value = mul(local[a], value)
        eps = sort_sign([i for i in used + list(rest) if parity[i]])
        right = add(right, value, eps * (-1) ** len(fam))
        unsigned = add(unsigned, value, (-1) ** len(fam))
        wrong = add(wrong, value, eps)
    ok(left == right, "expansion (3)")
    return left != unsigned, left != wrong


# --- (4)-(6): transport of local terms -----------------------------------------
def indices(slots, top):
    return [m for m in itertools.product(range(top + 1), repeat=slots)
            if sum(m) <= top]


def fact(m):
    return math.prod(math.factorial(i) for i in m)


def merge(m, axes):
    return tuple(sum(m[a::axes]) for a in range(axes))


def step(space, blocks, ratio, axes):
    """The matrix of Columns (6): {(target, source): value}."""
    out = {}
    for (w, g) in space:
        for (v, a) in space:
            if any(x > y for x, y in zip(g, a)):
                continue
            beta = tuple(y - x for x, y in zip(g, a))
            delta = merge(beta, axes)
            if v + sum(beta) <= w:
                out[(v, a), (w, g)] = (ratio ** sum(g) * Q(fact(delta), fact(beta))
                                       * blocks[w, v, delta])
    return out


def transport(rng):
    axes, labels, top = 2, 2, 5
    many = [(w, a) for w in (3, 4, 5) for a in indices(axes * labels, top - w)]
    for trial in range(40):
        blocks = {(w, v, d): Q(rng.randint(-5, 5), rng.randint(1, 4))
                  for w in (3, 4, 5) for v in (3, 4, 5)
                  for d in indices(axes, 2) if v + sum(d) <= w}
        fine, coarse = Q(1, rng.randint(4, 9)), Q(1, rng.randint(1, 3))
        big = step(many, blocks, fine / coarse, axes)
        for w, alpha in many:
            one = [(v, d) for v in (3, 4, 5) for d in indices(axes, w - 3)
                   if v + sum(d) <= w]
            small = step(one, blocks, fine / coarse, axes)

            def lift(rho, vec):
                """Rewrite a column on D^alpha(phi_A) in the list A."""
                out = {}
                for (v, d), c in vec.items():
                    for beta in indices(axes * labels, sum(d)):
                        if merge(beta, axes) == d:
                            key = v, tuple(x + y for x, y in zip(alpha, beta))
                            out[key] = (out.get(key, 0) + c * rho ** -sum(alpha)
                                        * Q(fact(d), fact(beta)))
                return {k: c for k, c in out.items() if c}

            def act(mat, vec):
                out = {}
                for (y, x), c in mat.items():
                    if x in vec:
                        out[y] = out.get(y, 0) + c * vec[x]
                return {k: c for k, c in out.items() if c}

            vec = {x: Q(rng.randint(-4, 4)) for x in one}
            ok(act(big, lift(fine, vec)) == lift(coarse, act(small, vec)),
               "transport of a local term")

    # Leibniz' rule with the numbers delta!/beta!, on random polynomials.
    for trial in range(60):
        deg = 4
        polys = [{m: Q(rng.randint(-4, 4)) for m in indices(axes, deg)}
                 for _ in range(labels)]
        alphas = [rng.choice(indices(axes, 1)) for _ in range(labels)]
        delta = rng.choice(indices(axes, 2))
        jets = []
        for p, a in zip(polys, alphas):
            jets.append({m: p.get(tuple(x + y for x, y in zip(m, a)), 0)
                         * Q(fact([x + y for x, y in zip(m, a)]), fact(m))
                         for m in indices(axes, deg)})
        left = sum(jets[0][m] * jets[1][k] for m in jets[0] for k in jets[1]
                   if tuple(x + y for x, y in zip(m, k)) == delta) * fact(delta)
        right = 0
        for beta in indices(axes * labels, sum(delta)):
            if merge(beta, axes) == delta:
                parts = beta[:axes], beta[axes:]
                right += Q(fact(delta), fact(beta)) * math.prod(
                    jets[i][parts[i]] * fact(parts[i]) for i in range(labels))
        ok(left == right, "Leibniz")


def powers(rng):
    """The order tau part of the inverse transport in (6) is O(M^(4-tau))."""
    axes, labels, top, big = 1, 2, 5, 3.0 ** 6
    many = [(w, a) for w in (3, 4, 5) for a in indices(axes * labels, top - w)]
    worst, sharp = 0.0, 0.0
    for trial in range(30):
        prod = {(x, x): 1.0 for x in many}
        scale, total = 1.0, {}
        for level in range(1, 13):
            blocks = {(w, v, d): big ** -w * ((v == w) + big ** -0.9
                                             * rng.uniform(-1, 1))
                      for w in (3, 4, 5) for v in (3, 4, 5)
                      for d in indices(axes, 2) if v + sum(d) <= w}
            mat = step(many, blocks, 1 / big, axes)
            new = {}
            for (y, x), c in prod.items():
                for (x2, z), e in mat.items():
                    if x2 == x:
                        new[y, z] = new.get((y, z), 0) + c * float(e)
            prod, scale = new, scale * big
            for (y, x), c in prod.items():
                tau = y[0] + sum(y[1])
                ratio = abs(c) * scale ** tau
                worst = max(worst, ratio)
                sharp = max(sharp, ratio * scale ** 0.5)
                total[y] = total.get(y, 0) + abs(c) * scale ** top
            for y, c in total.items():
                ok(c <= 40 * level * scale ** (top - y[0] - sum(y[1])),
                   "size of the coefficients (5)")
    ok(worst < 3, "power count in (6)")
    ok(sharp > 1e6, "the test cannot see a half power")
    return worst


# --- (7) ------------------------------------------------------------------------
def parity():
    """Contents are (curvatures, plus letters, minus letters, derivatives)."""
    def weight(c):
        return 2 * c[0] + Q(3, 2) * (c[1] + c[2]) + c[3]

    lists = [c for c in itertools.product(range(3), range(4), range(4), range(4))]
    seen = False
    # Rows of charge -1 and +1 in the plus output, and the class of each.
    rows = {-1: ((1, 0, 1, 1), Q(9, 2)), 1: ((1, 1, 0, 0), Q(7, 2))}
    for charge, (content, klass) in rows.items():
        ok(content[1] - content[2] == charge and weight(content) == klass, "row")
    for signs in itertools.combinations_with_replacement((-1, 1), 2):
        for field in ((0, 1, 1, 1), (0, 2, 0, 0), (2, 0, 0, 0), (1, 0, 2, 0)):
            total = [sum(z) for z in zip(*(rows[s][0] for s in signs), field)]
            w_a = 4 + 2 * Q(1, 2) + weight(field) - 4
            plus = signs.count(1)
            for c in lists:
                if (c[1] + c[2] - total[1] - total[2]) % 2:
                    continue
                spin = (c[2] + c[3] - total[2] - total[3]) % 2 == 0
                shift = c[1] - c[2] - total[1] + total[2]
                good = (weight(c) - w_a + plus) % 2 == 0
                if spin and shift % 4 == 0:
                    ok(good, "parity rule (7)")
                seen |= spin and not good
    ok(seen, "charge modulo two would not be enough")


# --- (10) -----------------------------------------------------------------------
def row_identity(rng):
    def r():
        return Q(rng.randint(1, 30), rng.randint(1, 9))

    for _ in range(400):
        k1, u1, u2 = r(), r() + 20, r()
        q, sharp, flat, first = r(), r(), r(), r()
        rn = k1 / (u1 - u2 / 2)
        e = [r() for _ in range(5)]
        e.append(q - 1 - sum(e))
        x = [r() for _ in range(5)]
        x.append(u1 / k1 - 1 - sum(x))
        y = [r() for _ in range(5)]
        y.append(u2 / k1 - sum(y))
        s = [r() - 3 for _ in range(6)]
        current = sharp + flat
        second = (current - sum(s) + first) / q
        total = sum(-rn * (x[i] - y[i] / 2) * sharp - k1 * y[i] / u2 * flat
                    + e[i] * second + s[i] for i in range(6))
        ok(total == -flat + (rn - 1) * sharp + (1 - 1 / q) * current
           + (1 - 1 / q) * first + sum(s) / q, "row identity (10)")
        ok(total - (first - second) == rn * sharp, "Rows (4)")


def main():
    rng = random.Random(20261229)
    pinned = pins()
    signs = minus = 0
    cases = [(p, k) for n in (2, 3, 4) for p in itertools.product((0, 1), repeat=n)
             for k in (1, 2, 3) if k <= n and all(p[:k])]
    for p, k in cases:
        for _ in range(3 if len(p) < 4 else 1):
            a, b = expansion(rng, p, k)
            signs, minus = signs + a, minus + b
    ok(signs > 0 and minus > 0, "the test cannot see the signs in (3)")
    transport(rng)
    worst = powers(rng)
    parity()
    row_identity(rng)
    print(f"PASS: {count} checks, {pinned} pinned inputs, {len(cases)} label "
          f"patterns, largest scaled transport {worst:.3f}")


if __name__ == "__main__":
    sys.exit(main())
