#!/usr/bin/env python3
"""Exact finite checks for the gluino equation rows of every weight (Issue 305).

Only finite identities are tested. The estimates and limits are in
overlap_gluino_equations_dec29.md and in the notes that it cites.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha1
from itertools import combinations, product
from pathlib import Path
import re

COUNT = Counter()
NONZERO = Counter()
NOTE = "overlap_gluino_equations_dec29.md"


def check(name, fact, *data):
    if not fact:
        raise AssertionError((name, *data))
    COUNT[name] += 1


def inputs():
    root = Path(__file__).resolve().parent
    text = (root / NOTE).read_text()
    refs = re.findall(r"\]\(([^:()\s]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", text)
    check("reference count", len(refs) == text.count("\n* [") > 0, len(refs))
    for file, pin in refs:
        data = (root / file).read_bytes()
        check("input blobs", sha1(b"blob %d\0" % len(data) + data).hexdigest() == pin, file)


def sign(word):
    if len(set(word)) < len(word):
        return 0
    return (-1) ** sum(i > j for k, i in enumerate(word) for j in word[k+1:])


class Model:
    """Occupied blocks of Words, four coordinates each. No kernel joins two blocks.

    A letter is (kind, coordinate). Kinds: u an equation letter D X, p another
    physical letter, r an ordinary, e an equation and z an output column.
    """

    def __init__(self, blocks):
        self.blocks = blocks
        I = range(4 * len(blocks))
        self.size = len(I)
        self.dc = [[sum(self.d(i, h) * self.inv(h, j) for h in I) for j in I] for i in I]
        self.rest = [[self.inv(i, j) - self.dc[i][j] for j in I] for i in I]
        self.mutual = [[sum(self.rest[i][h] * self.d(j, h) for h in I) for j in I] for i in I]
        self.value = lru_cache(None)(self._value)

    def inv(self, i, j):
        if i // 2 != j // 2 or i % 2 == j % 2:
            return 0
        return (1 if i % 4 < 2 else -1) * (1 if i % 2 == 0 else -1)

    def d(self, i, j):
        if i % 2 != j % 2 or i // 4 != j // 4:
            return 0
        c, s = self.blocks[i // 4]
        return c * c if i // 2 == j // 2 else c * s * (1 if i % 4 < 2 else -1)

    def phi(self, word):
        out = (-1) ** sum(i // 4 > j // 4 for k, i in enumerate(word) for j in word[k+1:])
        for n, (c, s) in enumerate(self.blocks):
            part = [i % 4 for i in word if i // 4 == n]
            if len(part) % 2:
                return 0
            if not part:
                out *= c * c
            elif len(part) == 2:
                (a, b) = part
                out *= 0 if a // 2 == b // 2 or a % 2 == b % 2 else c * s * (1 if a % 2 == 0 else -1)
            else:
                out *= -s * s * sign(part)
        return out

    def pair(self, x, y):
        (a, i), (b, j) = x, y
        if a in "up" and (b in "up" or b == "z") or b in "up" and a == "z":
            return 0
        if a in "up":
            return self.dc[i][j] if a == "u" else self.inv(i, j)
        if b in "up":
            return -self.pair(y, x)
        if a == b == "r":
            return self.inv(i, j) + 2 * (i - j)
        return 0 if a == b else self.inv(i, j)

    def _value(self, unread, kept=()):
        if not unread:
            return self.phi(kept)
        x, tail = unread[0], unread[1:]
        a, i = x
        if a == "u":
            out = sum(self.d(i, h) * self.value(tail, kept + (h,)) for h in range(self.size) if self.d(i, h))
        else:
            out = 0 if a == "e" else self.value(tail, kept + (i,))
        for k, y in enumerate(tail):
            v = self.pair(x, y)
            if v:
                out += (-1) ** k * v * self.value(tail[:k] + tail[k+1:], kept)
        return out

    def kernel(self, i, y):
        b, j = y
        return {"r": self.inv(i, j), "e": self.dc[i][j], "u": self.mutual[i][j]}.get(b, self.rest[i][j])

    def delete(self, i, word, first=0):
        """Delete the letters of word from position first on, with ordered signs."""
        return sum((-1) ** k * self.kernel(i, word[k]) * self.value(word[:k] + word[k+1:])
                   for k in range(first, len(word)) if self.kernel(i, word[k]))

    def row(self, i, P, word):
        """The row (2): equation letter i, stencil letters P, minus its own contacts."""
        full = P + word
        own = sum((-1) ** k * self.kernel(i, full[k]) * self.value(full[:k] + full[k+1:]) for k in range(len(P)))
        return self.value((("u", i),) + full) - own


ANGLES = (((F(3, 5), F(4, 5)), (F(5, 13), F(-12, 13))),
          ((F(0), F(1)), (F(3, 5), F(4, 5))),
          ((F(3, 5), F(-4, 5)), (F(0), F(1))))


def rows():
    stencils = [(("p", 1),), (("p", 2),), (("p", 0), ("p", 3)), (("p", 1), ("p", 2), ("p", 3))]
    others = (("u", 3), ("r", 0), ("p", 4), ("z", 1), ("p", 0), ("e", 6), ("u", 5), ("e", 1), ("z", 3), ("r", 3))
    far = (("u", 5), ("p", 4), ("r", 7), ("e", 6), ("p", 6), ("z", 5), ("u", 7), ("r", 4))
    for blocks in ANGLES:
        m = Model(blocks)
        for P in stencils:
            for n in range(6):
                for word in combinations(others, n):
                    if (1 + len(P) + n) % 2:
                        continue
                    for i in range(4):
                        left = m.row(i, P, word)
                        check("only outside letters are deleted", left == m.delete(i, P + word, len(P)), i, P, word)
                        NONZERO["row beside a joined word"] += bool(left)
                        full = P + word
                        for k in range(len(P), len(full)):
                            if m.kernel(i, full[k]) and m.value(full[:k] + full[k+1:]):
                                NONZERO["outside letter of kind " + full[k][0]] += 1
            # Every other letter in the second block, so no kernel reaches the row.
            for n in range(7):
                for word in combinations(far, n):
                    if (1 + len(P) + n) % 2:
                        continue
                    for i in range(4):
                        check("separated row vanishes", m.row(i, P, word) == 0, i, P, word)
                        NONZERO["same word with the own contacts kept"] += bool(m.value((("u", i),) + P + word))
    kinds = ["outside letter of kind " + k for k in "uprez"]
    for name in ["row beside a joined word", "same word with the own contacts kept"] + kinds:
        check("nonzero values occur", NONZERO[name] > 50, name)


def literal(m, rows, word):
    """Product of rows (i, P) on word, each with the contacts inside itself removed."""
    if not rows:
        return m.value(word)

    def expand(k, letters):
        # letters: the full ordered word, with entries (row index or None, letter)
        if k == len(rows):
            return m.value(tuple(x for _, x in letters))
        out = expand(k + 1, letters)
        at = next(n for n, (tag, x) in enumerate(letters) if tag == (k, "u"))
        for n, (tag, x) in enumerate(letters):
            if tag == (k, "p"):
                kernel = m.kernel(rows[k][0], x)
                if kernel:
                    left = [y for q, y in enumerate(letters) if q not in (at, n)]
                    out -= (-1) ** (n - at - 1) * kernel * expand(k + 1, left)
        return out

    letters = []
    for k, (i, P) in enumerate(rows):
        letters += [((k, "u"), ("u", i))] + [((k, "p"), x) for x in P]
    return expand(0, letters + [(None, x) for x in word])


def two_rows():
    """Closed form for two literal rows: contacts between them and with the word only."""
    words = ((), (("r", 0), ("z", 3)), (("p", 0), ("e", 2)), (("p", 4), ("r", 7)), (("u", 5), ("z", 6)))
    stencils = ((("p", 0),), (("p", 1),), (("p", 2),), (("p", 3),), (("p", 0), ("p", 1), ("p", 2)))
    for blocks in ANGLES:
        m = Model(blocks)
        for i, j, P, Q, word in product(range(4), range(4), stencils, stencils, words):
            left = literal(m, ((i, P), (j, Q)), word)
            # The first row meets the letter of the second.
            want = (-1) ** len(P) * m.mutual[i][j] * m.value(P + Q + word)
            # Row one deletes x outside P, row two deletes y outside Q.
            full = P + Q + word
            p, q = len(P), len(P) + len(Q)
            for x in range(p, len(full)):
                kx = m.kernel(i, full[x])
                if not kx:
                    continue
                rest = full[:x] + full[x+1:]
                for y in range(len(full)):
                    if y == x or p <= y < q:
                        continue
                    ky = m.kernel(j, full[y])
                    if ky:
                        z = y - (y > x)
                        # x passes P, the letter of row two and what follows; that letter then passes P.
                        want += (-1) ** (x + 1 + p + z) * kx * ky * m.value(rest[:z] + rest[z+1:])
            check("two rows: only mutual and outer contacts", left == want, blocks, i, j, P, Q, word)
            NONZERO["two rows"] += bool(left)
    check("nonzero values occur", NONZERO["two rows"] > 100)


def numbers():
    """Separated literal rows plus numbers act as the product of the numbers."""
    far = (("r", 8), ("p", 9), ("z", 10), ("e", 11), ("p", 11), ("u", 8))
    stencils = ((("p", 1),), (("p", 2),), (("p", 0), ("p", 1), ("p", 3)))
    n1, n2 = F(2, 3), F(-5, 7)
    for blocks in ((ANGLES[0][0], ANGLES[0][1], (F(4, 5), F(3, 5))), (ANGLES[1][0], ANGLES[0][0], ANGLES[2][0])):
        m = Model(blocks)
        for i, j, P, Q in product(range(4), range(4), stencils, stencils):
            Q = tuple((a, c + 4) for a, c in Q)
            one, two = (i, P), (j + 4, Q)
            for n in (0, 2, 4):
                for word in combinations(far, n):
                    rest = m.value(word)
                    total = (literal(m, (one, two), word) + n1 * literal(m, (two,), word)
                             + n2 * literal(m, (one,), word) + n1 * n2 * rest)
                    check("separated rows leave their numbers", total == n1 * n2 * rest, blocks, one, two, word)
                    raw = m.value((("u", i),) + P + (("u", j + 4),) + Q + word)
                    NONZERO["separated rows with the own contacts kept"] += bool(raw)
                    NONZERO["value of the separated rest"] += bool(rest)
    for name in ("separated rows with the own contacts kept", "value of the separated rest"):
        check("nonzero values occur", NONZERO[name] > 100, name)


def derivative():
    """The summation by parts row vanishes on the multiplied test, not before it."""
    L = 9
    v = [F((3 * n * n + 5 * n) % 11 - 4, 3) for n in range(L)]
    test = [F((7 * n + n * n * n) % 13, 5) for n in range(L)]
    cd = lambda f: [(f[(n + 1) % L] - f[(n - 1) % L]) / 2 for n in range(L)]
    dot = lambda f, g: sum(x * y for x, y in zip(f, g))
    for cut in product((F(0), F(1, 2), F(1)), repeat=4):
        mult = [F(1)] * (L - 4) + list(cut)
        whole = [a * b for a, b in zip(mult, test)]
        check("summation by parts on the whole test", dot(cd(v), whole) + dot(v, cd(whole)) == 0, cut)
        early = [a * b for a, b in zip(mult, cd(test))]
        NONZERO["derivative taken before the multiplier"] += bool(dot(cd(v), whole) + dot(v, early))
    check("nonzero values occur", NONZERO["derivative taken before the multiplier"] > 50)


def weights():
    # Colour vectors P by twice their weight: X (3), F (4). Equations: gluino 5, gauge 6.
    stencil = {3: 4, 4: 6}
    gluino = {w + 5: 4 * n for w, n in stencil.items()}
    gauge = {w + 6: 4 * n for w, n in stencil.items()}
    check("sixteen rows of weight four, all gluino", gluino[8] == 16 and 8 not in gauge)
    check("forty rows of weight nine halves", (gluino[9], gauge[9]) == (24, 16))
    # Table 1 of Field equations: dim V_w and the independent free fields.
    dim, free = {6: 6, 7: 24, 8: 85, 9: 196}, {6: 6, 7: 24, 8: 69, 9: 156}
    for low, top, rows in ((6, 8, gluino[8]), (7, 9, gluino[9] + gauge[9])):
        null = dim[low] * 5 + dim[top] - free[low] - free[top]
        check("null space is derivatives plus rows", null == 4 * dim[low] + rows, top, null)


if __name__ == "__main__":
    for test in (inputs, rows, two_rows, numbers, derivative, weights):
        test()
    for key, value in sorted(COUNT.items()):
        print(f"{key}: {value}")
    for key, value in sorted(NONZERO.items()):
        print(f"  nonzero, {key}: {value}")
    print(f"PASS {sum(COUNT.values())} exact finite checks in {len(COUNT)} groups")
    print("Uniform and limiting claims require the written estimates.")
