"""Integer exterior algebra with kernel tops, ties and marked high incidences."""
from functools import lru_cache
from itertools import product
from math import prod
from random import Random


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


class Model:
    """Real quaternionic coordinates, with two spins per line.

    The singular weights have the order of the positive centered heights.
    They are independent finite algebra inputs, not simulated gauge data.
    """

    prices = (7, 7, 3, 1)
    heights = (1, 1, 2, 3)

    def __init__(self, plus, minus):
        self.k = {1: plus, -1: minus}
        self.top = tuple((s, i) for s in (1, -1) for i in range(2*self.k[s]))

    def unit(self, s, j):
        return s, tuple(int(i == j) for i in range(2*(4+self.k[s])))

    def row(self, s, rng):
        return s, tuple(rng.randint(-2, 2) for _ in self.unit(s, 0)[1])

    @staticmethod
    def partner(x):
        s, a = x
        return s, tuple((-1 if i % 2 == 0 else 1)*a[i ^ 1] for i in range(len(a)))

    def project(self, x, allowed):
        s, a = x
        h = (0,)*self.k[s]+self.heights
        return s, tuple(v if h[i//2] in allowed else 0 for i, v in enumerate(a))

    def mixed(self, x, y, bands=(1, 2, 3)):
        s, a = x
        t, b = y
        if s == t:
            return 0
        a, b = a[2*self.k[s]:], b[2*self.k[t]:]
        return sum(p*(a[2*i]*b[2*i+1] - a[2*i+1]*b[2*i])
                   for i, p in enumerate(self.prices) if self.heights[i] in bands)

    @lru_cache(maxsize=100000)
    def exterior(self, rows, j, broad, marked):
        # Peel the entire prescribed kernel, then expand at the first row.
        # If the mark is used on the kernel, later incidences are ordinary.
        if len(rows) < len(self.top)-j or len(rows) % 2 != (len(self.top)-j) % 2:
            return 0
        if j < len(self.top):
            s, q = self.top[j]
            return sum((-1)**i * a[q] * self.exterior(
                rows[:i]+rows[i+1:], j+1, broad, marked and i != 0)
                for i, (t, a) in enumerate(rows) if s == t and a[q])
        if not rows:
            return (-1)**self.k[-1]
        bands = (1, 2) if broad and not marked else (1, 2, 3)
        z = 0
        for i in range(1, len(rows)):
            c = self.mixed(rows[0], rows[i], bands)
            if c:
                z += (-1)**(i+1)*c*self.exterior(rows[1:i]+rows[i+1:], j, broad, False)
        return z

    def word(self, rows, star=False, marked=False):
        return self.exterior(tuple(rows), 0, star, marked)

    def positive(self, labels):
        rows = tuple(y for x in labels for y in (x, self.partner(x)))
        p = prod(x[0] for x in labels)*self.word(rows)
        check(p >= 0, ("sign", self.k, labels, p))
        return p

    def variation(self, labels, mark):
        fixed = () if not mark else (mark, self.partner(mark))
        full = () if not mark else (mark,)
        choices = [(x, self.partner(x)) for x in labels]
        lhs = sum(self.word(fixed+r)**2 for r in product(*choices))
        rhs = 0
        for mask in product((0, 1), repeat=len(labels)):
            a, b = (full+tuple(x for i, x in enumerate(labels) if mask[i] == t)
                    for t in (0, 1))
            rhs += self.positive(a)*self.positive(b)
        check(lhs == rhs, ("variation", self.k, lhs, rhs))

    def duplicate(self, roster, mark):
        # Fixed-width independent representative and spin sums, including
        # repetitions across both copies of the roster. No sign removal.
        fixed = () if not mark else (mark, self.partner(mark))
        full = () if not mark else (mark,)
        bases = [tuple(self.unit(s, 2*i) for i in range(2)) for s in roster]
        paired = [tuple(y for x in basis for y in (x, self.partner(x))) for basis in bases]
        trace = sum(self.positive(full+r) for r in product(*bases))
        square = sum(self.word(fixed+r)**2 for r in product(*(paired*2)))
        check(trace**2 <= square, ("duplicate", self.k, roster, trace, square))
        if mark:
            projected = (mark, self.project(self.partner(mark), (0, 1)))
            trimmed = sum(self.word(projected+r)**2 for r in product(*(paired*2)))
            check(trimmed == square, ("partner", self.k))
        return int(trace > 0)

    def high(self, f, plus, minus, high):
        # Slot order is mark, plus, low minus, high minus. Peel the last
        # slot with sign (-1)^i in zero-based indexing at even length.
        old = plus+minus
        target = tuple(self.project(x, (0, 1)) for x in old)
        first = self.word((f,)+target+(high,))
        correction = 0
        for j, x in enumerate(plus):
            coefficient = self.mixed(x, high, (2,))
            correction += (-1)**(1+j)*coefficient*self.word((f,)+target[:j]+target[j+1:])
        observed = self.word((f,)+old+(high,), star=True, marked=True)
        check(first + correction == observed, ("high", self.k, first, correction, observed))
        return int(first != 0 and correction != 0)

    def masks(self, f, rows):
        # Test the unique missing height and all full-word high expansions.
        labels = tuple(self.project(f, (h,)) for h in range(4))
        direct = 0
        predicted = 0
        for h in product(range(4), repeat=len(rows)):
            r = tuple(self.project(x, (c,)) for x, c in zip(rows, h, strict=True))
            values = [self.word((g,)+r) for g in labels]
            total = self.word((f,)+r)
            check(sum(x != 0 for x in values) <= 1 and sum(values) == total, ("height", h))
            low = tuple(x for x, c in zip(r, h, strict=True) if c < 2)
            high = tuple(x for x, c in zip(r, h, strict=True) if c >= 2)

            def remove(z, allow_mark):
                if not z:
                    return abs(self.word((f,)+low))
                # A singleton high argument is read with the original mark.
                if len(z) == 1 and allow_mark:
                    return abs(self.word((f,)+low+z))
                if allow_mark:
                    return sum(abs(self.word((f,)+low+(x,)))*self.high_pairs(z[:i]+z[i+1:])
                               for i, x in enumerate(z))
                return self.high_pairs(z)*abs(self.word((f,)+low))

            cost = remove(high, bool(len(high) % 2))
            check(abs(total) <= cost, ("mask", h, total, cost))
            direct += sum(map(abs, values))
            predicted += cost
        check(direct <= predicted, "total")
        return 4**len(rows), int(direct != 0)

    def high_pairs(self, rows):
        if not rows:
            return 1
        return sum(abs(self.mixed(rows[0], rows[i]))*self.high_pairs(rows[1:i]+rows[i+1:])
                   for i in range(1, len(rows)))


def main():
    rng = Random(2900541)
    variation = copies = positive = high = both = heights = live = 0
    for kp, km in ((0, 0), (1, 1), (2, 0), (0, 2)):
        m = Model(kp, km)
        f = m.row(1, rng)
        for n in (0, 2, 4, 6):
            for _ in range(4):
                labels = tuple(m.row(rng.choice((1, -1)), rng) for _ in range(n))
                for mark in ((), f):
                    m.variation(labels, mark)
                    variation += 1
        for n in range(4):
            for signs in product((1, -1), repeat=n):
                positive += m.duplicate(signs, f if n % 2 else ())
                copies += 1
        for a, b in ((0, 0), (1, 1), (2, 0), (0, 2), (2, 2), (3, 1), (1, 3)):
            for _ in range(25):
                plus = tuple(m.row(1, rng) for _ in range(a))
                minus = tuple(m.project(m.row(-1, rng), (0, 1)) for _ in range(b))
                y = m.project(m.row(-1, rng), (2, 3))
                both += m.high(m.row(1, rng), plus, minus, y)
                high += 1
        for n in (1, 3, 5):
            for a in range(n+1):
                rows = tuple(m.row(1 if i < a else -1, rng) for i in range(n))
                count, nz = m.masks(f, rows)
                heights += count
                live += nz
        m.exterior.cache_clear()
    check(positive > 5 and both > 20 and live > 5, (positive, both, live))
    print(f"PASS {variation} variations, {copies} doubled rosters ({positive} positive), "
          f"{high} high-row identities ({both} with both terms), {heights} height tuples")


if __name__ == "__main__":
    main()
