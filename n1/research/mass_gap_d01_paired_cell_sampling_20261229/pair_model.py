"""Integer model of the centered word. All rows are in native coordinates."""
from functools import lru_cache
from itertools import combinations


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def partner(a):
    sign, x = a
    return sign, tuple(value for i in range(0, len(x), 2)
                       for value in (-x[i+1], x[i]))


def project(a, labels, c):
    sign, x = a
    return sign, tuple(v if labels[sign][i] == c else 0 for i, v in enumerate(x))


def pair_subsets(items):
    for n in range(len(items) + 1):
        for left in combinations(range(len(items)), n):
            yield tuple(items[i] for i in left), tuple(
                item for i, item in enumerate(items) if i not in left)


def paired(word, sign, rows):
    unfolded = tuple(r for a in rows for r in (a, partner(a)))
    value = sign(rows) * word(unfolded)
    require(value >= 0, (rows, value))
    return value


class Native:
    """k counts quaternion kernel lines. Each positive height carries two slots per line."""

    def __init__(self, kplus, kminus, heights):
        self.k = {1: kplus, -1: kminus}
        self.heights = tuple(heights)
        self.labels = {sign: tuple(
            h for c in (0,) * k + self.heights for h in (c, c))
            for sign, k in self.k.items()}
        self.dummies = tuple((s, i) for s in (1, -1) for i in range(2 * self.k[s]))

    def row(self, sign, rng):
        return sign, tuple(rng.randint(-2, 2) for _ in self.labels[sign])

    @staticmethod
    def sign(roster):
        return (-1) ** sum(s == -1 for s, _ in roster)

    def mass(self, rows):
        return paired(self.word, self.sign, rows)

    def cross(self, a, b, low=None):
        if a[0] == b[0]:
            return 0
        if a[0] == -1:
            return -self.cross(b, a, low)
        return sum((0 if h == 9 else 9 - h) *
                   a[1][2 * self.k[1] + 2*j + i] * b[1][2 * self.k[-1] + 2*j + i]
                   for j, h in enumerate(self.heights)
                   for i in range(2) if low is None or h in low)

    def word(self, rows, low=None, marked=False, cut_mark=False):
        # A kernel coordinate must be filled once. Dummy rows have
        # no mutual pairing. All orders are the original orders.
        n, z = len(rows), len(self.dummies)
        if n < z or (n + z) % 2:
            return 0
        if sum(s for s, _ in rows) != 2 * (self.k[1] - self.k[-1]):
            return 0
        mat = [[0] * (n + z) for _ in range(n + z)]
        for i, a in enumerate(rows):
            for j in range(i+1, n):
                keep = None if marked and i == 0 and not cut_mark else low
                mat[i][j] = self.cross(a, rows[j], keep)
            for j, (sign, k) in enumerate(self.dummies, n):
                if a[0] == sign:
                    mat[i][j] = a[1][k]

        @lru_cache(None)
        def pf(indices):
            if not indices:
                return 1
            i = indices[0]
            return sum((1 if pos % 2 else -1) * mat[i][j] *
                       pf(indices[1:pos] + indices[pos+1:])
                       for pos, j in enumerate(indices[1:], 1) if mat[i][j])

        # Moving all dummy columns past the matching kernel rows
        # costs (-1)^(z/2). Minus kernel lines use the source sign.
        return (-1) ** (z // 2 + self.k[-1]) * pf(tuple(range(n+z)))
