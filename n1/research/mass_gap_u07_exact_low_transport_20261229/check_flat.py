"""Exact Fourier and alias checks on the free four-AP overlap at side 6."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import prod


COUNTS = Counter()


def check(key, test):
    if not test:
        raise ArithmeticError(key)
    COUNTS[key] += 1


@dataclass(frozen=True)
class K:
    """The real field Q(sqrt(3))."""
    a: Q
    b: Q = Q(0)

    def __add__(self, other):
        x = as_k(other)
        return K(self.a + x.a, self.b + x.b)

    __radd__ = __add__

    def __neg__(self):
        return K(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        x = as_k(other)
        return K(self.a * x.a + 3 * self.b * x.b, self.a * x.b + self.b * x.a)

    __rmul__ = __mul__

    def __pow__(self, n):
        if not n:
            return ONE
        half = self ** (n // 2)
        return half * half * (self if n % 2 else ONE)

    def __truediv__(self, other):
        x = as_k(other)
        norm = x.a*x.a - 3*x.b*x.b
        return self * K(Q(x.a, norm), Q(-x.b, norm))

    def pos(self):
        if self.b >= 0:
            return self.a > 0 or 3*self.b*self.b > self.a*self.a
        return self.a > 0 and self.a*self.a > 3*self.b*self.b


def as_k(x):
    return x if isinstance(x, K) else K(x)


ZERO, ONE, ROOT = K(0), K(1), K(0, 1)
ZETA = (ROOT / 2, ONE / 2)


def cmul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def csum(items):
    a, b = zip(*items, strict=True)
    return sum(a, ZERO), sum(b, ZERO)


def cscale(r, w):
    return r*w[0], r*w[1]


def exponentials():
    a = [(ONE, ZERO)]
    for _ in range(12):
        a.append(cmul(a[-1], ZETA))
    check("primitive twelfth root", a[12] == a[0] and len(set(a[:-1])) == 12)
    check("seam sign", a[6] == (-ONE, ZERO))
    for j in range(12):
        x, y = a[j]
        check("unit phase", x*x+y*y == ONE)
        check("inversion", (x, -y) == a[-j-1])
    return a[:-1]


def transport(z):
    # Uniform centered probability box at L=3, smoothing order J=6.
    # Keep the integer numerators. The wave and the denominator are common.
    box = Counter(sum(v) for v in product((-1, 0, 1), repeat=5))
    positive = [[0]*6 for _ in range(2)]
    signed = [[0]*6 for _ in range(2)]
    for i in range(2):
        for r, w in box.items():
            turns, j = divmod(3*i + r, 6)
            signed[i][j] += (-1 if turns % 2 else 1) * w
            positive[i][j] += w
    check("row sum", all(sum(a) == 3**5 for a in positive))
    check("column sum", all(sum(a) == 3**4 for a in zip(*positive, strict=True)))
    check("four-dimensional volume factor", (3**4)**4 * 3**4 == (3**5)**4)
    check("nontrivial spin seam", positive != signed)
    for j in range(1, 12, 2):
        h = (ONE + 2*z[j][0])**5
        for i in range(2):
            expected = cscale(h, z[3*i*j % 12])
            read = lambda mat: csum([cscale(w, z[t*j % 12]) for t, w in enumerate(mat[i])])
            check("native displacement", read(signed) == expected)
            check("omitting seam is wrong", read(positive) != expected)
    return signed


def spectrum(z):
    modes = tuple(range(1, 12, 2))
    aliases = defaultdict(list)
    low = set()
    for p in product(modes, repeat=4):
        # X = k + i gamma.sin. Its polar half-overlap has squared
        # height (1+k/sqrt(k^2+|sin|^2))/2. Check q = 1/2 by sign.
        lap = [ONE-z[j][0] for j in p]
        k = sum(lap) - ONE
        rho2 = k*k + sum(z[j][1]**2 for j in p)
        check("gapped Wilson kernel", rho2 == ONE + sum(lap)**2 - sum(r*r for r in lap))
        check("no threshold rounding", k != ZERO and rho2.pos())
        soft = not k.pos()
        check("actual low label", soft == all(j in (1, 11) for j in p))
        if soft:
            low.add(p)
        amp = prod(1 + 2*z[j][0] for j in p)**5
        aliases[tuple(j % 4 for j in p)].append((p, amp))
    check("twelve physical slots", len(low)*4*3 == 192)
    check("rank ratio", len(aliases) == 2**4 and len(low)*3**4 == 6**4)
    return low, aliases


def lifts(low, aliases, signed):
    axis = [sum(a*b for a, b in zip(signed[0], c, strict=True)) for c in signed]
    check("direct position-space Gram", axis[1] == 0 and axis[0] > 0)
    expected = ((1+ROOT)**10+(1-ROOT)**10+ONE)**4
    check("full Gram in frequency units", expected == K(3**4 * axis[0]**4))
    for group in aliases.values():
        check("full alias multiplicity", len(group) == 81)
        ((p0, b0),) = [(p, b) for p, b in group if p in low]
        mass = sum(b**2 for p, b in group)
        check("full Gram", mass == expected)
        retained = b0*b0 / mass
        loss = ONE - retained
        check("normalized loss positive", loss.pos())
        check("exact upper test", (K(Q(1, 2500)) - loss).pos())
        check("exact lower test", (loss - K(Q(1, 10000))).pos())
        check("cut-first counterexample", b0*b0 / (b0*b0) == ONE and retained != ONE)
        # The low space fills this output bin. The unique high minimizer
        # moves the complete input into the principal mode.
        check("closed low reconstruction", b0 == (1+ROOT)**20)
        for p, b in group:
            g = b / b0
            check("lift preserves output", b0*g == b)
            check("principal fixed", (g == ONE) == (p == p0))
            x = b0*b / mass
            check("clamped equation", g - (ONE-retained)*g == x)
        price = sum((b/b0)**2 for _, b in group)
        check("minimax constant", price * retained == ONE)
        # A full hidden vector which mixes low and high components.
        hidden = [((ONE if p == p0 else ZERO) - b*b0/mass) for p, b in group]
        check("invisible mix", sum(y*b for y, (_, b) in zip(hidden, group, strict=True)) == ZERO)
        check("sharp dual ratio", sum(x*x for x in hidden) == loss)
        high = sum(x*x for x, (p, _) in zip(hidden, group, strict=True) if p != p0)
        check("minimax witness", high * price == loss)
    return loss


def schedules():
    """Unnormalized centered boxes, independent of floating Fourier sampling."""
    def append_box(old, width, stride):
        result = Counter()
        for h in range(-(width//2), width//2+1):
            for z, value in old.items():
                result[z+h*stride] += value
        return result

    for ratios, orders in [
        ((3,), (5,)), ((3, 3), (5, 6)), ((9, 3), (5, 5)),
        ((3, 3, 3), (5, 6, 7)), ((3, 9, 3), (6, 6, 7)),
        ((9, 3, 3), (5, 6, 6)), ((3, 3, 3, 3), (5, 6, 7, 8)),
    ]:
        m = prod(ratios)
        direct = Counter({0: 1})
        grouped = Counter({0: 1})
        for i, (ratio, order) in enumerate(zip(ratios, orders, strict=True)):
            for _ in range(order):
                direct = append_box(direct, ratio, prod(ratios[i+1:]))
            for _ in range(order - (orders[i-1] if i else 0)):
                grouped = append_box(grouped, prod(ratios[i:]), 1)
        check("exact box factorization", direct == grouped)
        check("path count", sum(direct.values()) == prod(r**p for r, p in
                                                      zip(ratios, orders, strict=True)))
        check("reflection", all(direct[j] == direct[-j] for j in direct))
        cells = Counter()
        for i, a in direct.items():
            cells[i % m] += a
        check("uniform output columns", len(cells) == m and len(set(cells.values())) == 1)
        # Fold and apply the seam at every intermediate measurement.
        for root in range(2):
            side, row = 2, Counter({root: 1})
            for ratio, order in zip(ratios, orders, strict=True):
                side *= ratio
                step = Counter({0: 1})
                for _ in range(order):
                    step = append_box(step, ratio, 1)
                inner = Counter()
                for i, a in row.items():
                    for h, b in step.items():
                        turns, j = divmod(ratio*i+h, side)
                        inner[j] += (-1 if turns % 2 else 1)*a*b
                row = inner
            final = Counter()
            for h, a in grouped.items():
                turns, j = divmod(m*root+h, 2*m)
                final[j] += (-1 if turns % 2 else 1)*a
            check("AP seam after composition", final == row)
        extras = sum(Q(prod(ratios[i:]), m)**2 * (orders[i]-orders[i-1])
                     for i in range(1, len(ratios)))
        check("extra order reserve", extras <= Q(1, 8))
    # With pi < 22/7, u/3 <= 11/21. The quotient is increasing.
    v = Q(11, 21)**10
    check("numerical alias slack", v < Q(1, 640))
    check("sum over four coordinates", (1 + Q(20, 9)*v)**4-1 < 10*v < Q(1, 64))
    check("principal amplitude slack", 1-Q(11, 7)**2/48 > Q(9, 10))
    check("kernel floor", (1-Q(1, 64))/4 == Q(63, 256))


if __name__ == "__main__":
    schedules()
    roots = exponentials()
    stencil = transport(roots)
    loss = lifts(*spectrum(roots), stencil)
    print("PASS", sum(COUNTS.values()), "exact checks in", len(COUNTS), "groups")
    print("Closed half-height-squared cut, squared sine between 1/10000 and 1/2500")
