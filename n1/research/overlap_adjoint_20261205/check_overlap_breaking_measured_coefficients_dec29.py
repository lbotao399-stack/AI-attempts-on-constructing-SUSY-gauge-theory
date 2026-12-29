#!/usr/bin/env python3
"""Finite checks for overlap_breaking_measured_coefficients_dec29.md.

Exact rational tests of the row identities (1), (2) and the residual in (6), of
the bracket in (4) with a measured factor, of its restriction to sublists, and of
the expansion of several complete breakings by (1).  No estimate or limit is
tested.
"""
import hashlib
import itertools
import pathlib
import random
import re
from fractions import Fraction as Q

HERE = pathlib.Path(__file__).resolve().parent
NOTE = HERE / "overlap_breaking_measured_coefficients_dec29.md"
count = 0


def ok(condition, message):
    global count
    count += 1
    if not condition:
        raise SystemExit(f"FAIL: {message}")


def pins():
    found = re.findall(r"\]\(([^)#:]+\.md)\)[^\n]*\n?\s*\*\*([0-9a-f]{40})\*\*",
                       NOTE.read_text())
    ok(len(found) == 8, "number of pinned inputs")
    for name, digest in found:
        data = (HERE / name).read_bytes()
        ok(hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() == digest,
           f"pin {name}")
    return len(found)


# --- linear identities in the free symbols J#, Jb, F, S_1..S_6 ------------------
def lin(*terms):
    out = {}
    for c, v in terms:
        for k, x in v.items():
            out[k] = out.get(k, 0) + c * x
    return {k: x for k, x in out.items() if x}


def rows(rng):
    """Rows (3): everything from its own data, then (1), (2) and (6)."""
    def r():
        return Q(rng.choice([-1, 1]) * rng.randint(1, 9), rng.randint(1, 9))
    while True:
        k1, u1, u2 = r(), r(), r()
        e = [r() for _ in range(6)]
        q = 1 + sum(e)
        if u1 != u2 / 2 and q:
            break
    kap = [(r(), r()) for _ in range(5)]
    kap.append((u1 / k1 - 1 - sum(k[0] for k in kap), u2 / k1 - sum(k[1] for k in kap)))
    rn = k1 / (u1 - u2 / 2)
    sharp, flat, F = {"J#": Q(1)}, {"Jb": Q(1)}, {"F": Q(1)}
    J = lin((1, sharp), (1, flat))
    S = [{f"S{i}": Q(1)} for i in range(6)]
    R = lin((1, J), *[(-1, s) for s in S])
    A = lin((1 / q, R), (1 / q, F))                       # Z E_2
    P = [lin((-rn * (k[0] - k[1] / 2), sharp), (-k1 * k[1] / u2, flat)) for k in kap]
    parts = [lin((1, P[i]), (e[i], A), (1, S[i])) for i in range(6)]
    b = lin(*[(1, p) for p in parts])
    ok(b == lin((rn, sharp), (1, F), (-1, A)), "identity (1)")
    ok(b != lin((1, sharp), (1, F), (-1, A)) or rn == 1, "control for r_N in (1)")
    label = lin(*[(1, P[i]) for i in range(6)], *[(e[i] / q, J) for i in range(6)])
    ok(label == lin((rn, sharp), (-1 / q, J)), "right column (2)")
    ok(lin((1, label), (1, flat)) == lin((rn - 1, sharp), (1 - 1 / q, J)),
       "sum of (2) with the projected current")
    # what is left after the right column: F and the residual (2) of Measured
    res = lin((1, A), (-1 / q, J))
    ok(res == lin((1 / q, F), *[(-1 / q, s) for s in S]), "residual of the gauge row")
    ok(lin((1, b), (-1, label)) == lin((1, F), (-1, res)), "residual of the breaking")


# --- exterior algebra, elements are {bitmask: coefficient} ----------------------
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
    return lin((1, a), (c, b))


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
    if not sets:
        yield ()
        return
    head, rest = sets[0], sets[1:]
    yield from families(rest)
    for f in families([s for s in rest if not set(s) & set(head)]):
        yield (head,) + f


class Word:
    """Labels with parities; even sources are products of two odd letters."""

    def __init__(self, parity, fields):
        self.parity, self.fields, self.src, pos = parity, fields, [], 0
        for p in parity:
            self.src.append(1 << pos if p else 3 << pos)
            pos += 1 if p else 2
        self.pos = pos

    def element(self, rng, p):
        return {m << self.pos: Q(rng.randint(-3, 3)) for m in range(1 << self.fields)
                if bin(m).count("1") % 2 == p and rng.random() < 0.5}

    def tee(self, a):
        out = {0: Q(1)}
        for i in a:
            out = mul(out, {self.src[i]: Q(1)})
        return out

    def order(self, a):
        b = sum(self.parity[i] for i in a)
        return -1 if b * (b - 1) // 2 & 1 else 1

    def exponential(self, local):
        e = {}
        for a, v in local.items():
            e = add(e, mul(self.tee(a), v), self.order(a))
        return exp(e, len(self.parity))

    def product(self, z, a):
        """The normalized product [a]."""
        mask, low = sum(self.src[i] for i in a), (1 << self.pos) - 1
        head = self.tee(a)[mask]
        return {k & ~low: self.order(a) * v / head
                for k, v in z.items() if k & low == mask}

    def random_local(self, rng):
        n = len(self.parity)
        return {a: self.element(rng, sum(self.parity[i] for i in a) % 2)
                for size in range(1, n + 1)
                for a in itertools.combinations(range(n), size)}


def bracket(word, local, nrows, labels):
    """The braces of (4) for the sublist `labels`, from local terms on it alone."""
    own = {a: v for a, v in local.items() if set(a) <= set(labels)}
    full = word.exponential(own)
    plain = word.exponential({a: v for a, v in own.items()
                              if len(a) == 1 or min(a) >= nrows})
    krows = [i for i in labels if i < nrows]
    value = word.product(plain, tuple(i for i in labels if i >= nrows))
    for k in reversed(krows):
        value = mul(local[(k,)], value)
    for fam in families([a for a in own if len(a) > 1 and min(a) < nrows]):
        if not fam:
            continue
        used = [i for a in fam for i in a]
        rest = tuple(i for i in labels if i not in used)
        term = word.product(full, rest)
        for a in reversed(fam):
            term = mul(local[a], term)
        eps = sort_sign([i for i in used + list(rest) if word.parity[i]])
        value = add(value, term, -eps * (-1) ** len(fam))
    return value, word.product(full, labels)


def coefficients(rng, parity, nrows):
    word = Word(parity, 5)
    local = word.random_local(rng)
    total = word.exponential(local)
    changed = 0
    for size in range(1, len(parity) + 1):
        for labels in itertools.combinations(range(len(parity)), size):
            inside, normal = bracket(word, local, nrows, labels)
            ok(normal == word.product(total, labels), "restriction of the coefficients")
            for p in (0, 1):                      # a measured factor of either parity
                m = word.element(rng, p)
                ok(mul(m, inside) == mul(m, normal), "bracket of (4)")
            if len(labels) > 1 and min(labels) < nrows and local[labels]:
                other = dict(local)               # control: a changed local term
                other[labels] = {k: 2 * v for k, v in local[labels].items()}
                changed += bracket(word, other, nrows, labels)[1] != normal
    return changed


def several(rng, spectators, rn):
    """[b b' I] for b = r J + F - A in every slot, with multilinear local terms."""
    parity = (1, 1) + spectators
    word = Word(parity, 5)
    n, kinds = len(parity), {"J": rn, "F": Q(1), "A": Q(-1)}
    table, wrong = {}, {}
    local = {}
    for size in range(1, n + 1):
        for a in itertools.combinations(range(n), size):
            slots = [i for i in a if i < 2]
            total = {}
            for pick in itertools.product(kinds, repeat=len(slots)):
                v = word.element(rng, sum(parity[i] for i in a) % 2)
                table[a, pick] = v
                c = Q(1)
                for k in pick:
                    c *= kinds[k]
                total = add(total, v, c)
            local[a] = total
    whole = word.product(word.exponential(local), tuple(range(n)))
    parts = {}
    for pick in itertools.product(kinds, repeat=2):
        own = {a: table[a, tuple(pick[i] for i in a if i < 2)] for a in local}
        term = word.product(word.exponential(own), tuple(range(n)))
        parts = add(parts, term, kinds[pick[0]] * kinds[pick[1]])
        wrong = add(wrong, term, abs(kinds[pick[0]] * kinds[pick[1]]))
    ok(whole == parts, "expansion of two breakings by (1)")
    return whole != wrong


def main():
    rng = random.Random(20261229)
    n = pins()
    for _ in range(200):
        rows(rng)
    changed = 0
    for parity, nrows in (((1, 0), 1), ((1, 1), 1), ((1, 1, 0), 2), ((1, 1, 1), 2),
                          ((1, 0, 1), 1), ((1, 1, 0, 1), 2)):
        for _ in range(4):
            changed += coefficients(rng, parity, nrows)
    ok(changed > 20, "a changed local coefficient is seen")
    signs = sum(several(rng, s, Q(3, 2)) for s in ((0,), (1,), (0, 1)) for _ in range(4))
    ok(signs > 6, "the sign of the gauge row is seen")
    print(f"PASS {count} checks, {n} pinned inputs")


if __name__ == "__main__":
    main()
