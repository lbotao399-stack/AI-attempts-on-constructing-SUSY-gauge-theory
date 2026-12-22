"""Issue #305. Finite arithmetic behind the physical-mass estimates.

Li Botao, human operator. OpenAI Codex GPT-6. No continuum assertion.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod

checks = Counter()


def verify(label, claim):
    if not claim:
        raise AssertionError(label)
    checks[label] += 1


def intervals():
    # Nonmonotone length losses. The one-sided doubling relation suffices.
    for n in (32, 96, 288, 864, 2592):
        size = n // 2
        loss = {j: j * 3 + (j * 19 + 5) % 17 for j in range(2, size + 1)}
        error = max(2 * loss[j] - loss[2 * j] for j in range(2, n // 4 + 1))
        for j in range(2, n // 4 + 1):
            k = j
            while k <= n // 4:
                k *= 2
            verify(
                "one-sided doubling",
                k * loss[j] <= j * loss[k] + (k - j) * error,
            )
        for d in (1, 2, 3, 5, 8):
            for k in range(24 * d, size + 1):
                left, right = (k + 2) // 3, 2 * k // 3
                span = range(left, right + 1)
                full = sum(loss[j] - loss[j - 2 * d] for j in span)
                upper = sum(loss[j] for j in range(right + 1 - 2 * d, right + 1))
                lower = sum(loss[j] for j in range(left - 2 * d, left))
                verify("arbitrary restriction", full == upper - lower <= upper)
                verify(
                    "reversal of the cut", list(span) == [k - j for j in reversed(span)]
                )


def trees():
    # beta=2**b, child n=2**j. Round n**(1/5) down to a dyadic.
    for b in range(1, 15):
        for top in (9 * b + 1, 12 * b + 3, 22 * b + 11):
            total = 0
            tail = Q(0)
            q = 2**top
            for j in range(top):
                n = 2**j
                joins = q // (2 * n)
                total += joins
                verify("cyclic powers", q // n == 2 * joins)
                if j >= 9 * b:
                    # Raise the high tree budget to the eighth power.
                    verify("high tree weight", (joins * 2) ** 8 * n**7 == q**8 // n)
                    # Geometric upper sum by packets of eight successive levels.
                    tail += Q(1, 2 ** ((j - 9 * b) // 8))
                    h = 2 ** (j // 5)
                    verify("first shell", h**5 <= n < (2 * h) ** 5)
                    # Low frequency trace h**(4+1/4), high trace n*h**(-3/4).
                    verify("lower shells", h**85 <= n**17)
                    verify("upper shells", n**20 <= 2**15 * h**15 * n**17)
            verify("sum over heights", total == q - 1 and tail < 16)
        # Original lattice, both reflected lengths, powers beyond beta**3.
        n = 32 * 3 ** (4 * b + 2)
        q = 2 ** (3 * b + 1)
        while n >= 24 * q:
            k, rem = divmod(n, q)
            verify("mixed lengths", (q - rem) * k + rem * (k + 1) == n)
            for length in (k, k + 1):
                u, count = q * length - n, 0
                if not u:
                    continue
                while 4 * abs(u) <= n:
                    verify("comparable lengths", n <= 3 * (n // 2 + u) - u <= 2 * n)
                    u *= 2
                    count += 1
                verify(
                    "period interpolation", n <= 4 * q * 2**count and 2 * abs(u) <= n
                )
            q *= 2


def mass_slot(v, m2):
    return v + m2 * (1 - v)


def sources():
    # Squared singular lists. Fourth powers remove both determinant roots.
    values = (Q(0), Q(1, 256), Q(1, 9), Q(1, 2), Q(1))
    for slots in combinations_with_replacement(values, 5):
        for r in range(6):
            for new in (Q(0), Q(1, 1024), Q(1), Q(4)):
                updated = sorted(list(slots[r:]) + [new] * r)
                verify(
                    "rank interlacing", all(x <= y for x, y in zip(updated, slots[r:]))
                )
                for m2 in (Q(1, 16), Q(1, 4)):
                    bound = 4**r * prod(mass_slot(v, m2) for v in slots) / m2**r
                    floor = prod(max(v, m2) for v in updated)
                    verify("updated surplus", floor <= bound)
                    if not prod(updated):
                        continue
                    other = prod(updated) * prod(max(v, m2) / v for v in slots[r:])
                    verify("original surplus", other <= bound)
                    count = max(
                        sum(v <= m2**2 for v in slots) - r,
                        sum(v <= m2**2 for v in updated),
                    )
                    verify("joint tail", prod(updated) / m2**count <= max(floor, other))
                    if not prod(slots):
                        verify("positive saturated source", other > 0 and r > 0)


def nonnormal():
    # Upper triangular updates [[a,x],[0,b]] of a diagonal singular form.
    # For roots of X**2-trace*X+determinant, compare the floored product
    # by squaring only when the floor lies between the two real roots.
    for a, b, x in product((Q(0), Q(1, 17), Q(2, 5), Q(1)), repeat=3):
        trace = a**2 + b**2 + x**2
        determinant = a**2 * b**2
        for m in (Q(1, 13), Q(1, 5), Q(1, 2)):
            f = m**2
            bound = 4 * mass_slot(a**2, f) * mass_slot(b**2, f) / f
            poly = f**2 - trace * f + determinant
            if poly >= 0:
                verify("both slots on one side", max(determinant, f**2) <= bound)
            else:
                lhs = 2 * bound - f * trace
                verify(
                    "one slot on each side",
                    lhs > 0 and lhs**2 >= f**2 * (trace**2 - 4 * determinant),
                )


def mass_marks():
    for slots in combinations_with_replacement((Q(0), Q(1, 64), Q(2, 7), Q(1)), 6):
        poly = [Q(1)]
        for v in slots:
            prev = poly
            poly = [Q(0)] * (len(prev) + 1)
            for j, entry in enumerate(prev):
                poly[j] += v * entry
                poly[j + 1] += (1 - v) * entry
        for scale in (2, 3, 4, 5, 16):
            m2 = Q(1, scale**2)
            weights = [c * m2**j for j, c in enumerate(poly)]
            den = prod(mass_slot(v, m2) for v in slots)
            verify("real mass expansion", sum(weights) == den)
            marked = sum(m2 * (1 - v) / mass_slot(v, m2) for v in slots)
            verify(
                "log derivative",
                marked * den == sum(j * w for j, w in enumerate(weights)),
            )
            shifted = prod(mass_slot(v, scale * m2) for v in slots)
            verify(
                "mark tilt", sum(scale**j * w for j, w in enumerate(weights)) == shifted
            )
            for limit in range(len(poly) + 1):
                verify(
                    "coefficient tail", scale**limit * sum(weights[limit:]) <= shifted
                )
            count = sum(v <= m2 for v in slots)
            verify("massive count", shifted >= den * Q(scale, 2) ** count)


def powers():
    kappa = Q(1, 100000)
    tau = Q(3, 8)
    for depth in (Q(3, 4), Q(2, 3)):
        verify("transmission rank", 2 - depth > 3 * tau)
        verify("increment", Q(6, 7) > 4 * tau - depth)
        verify("inverse threshold", depth - tau > 0)
        verify("rank absorption", 1 + depth > 4 * tau)
    verify("shorter end", Q(6, 7) + Q(2, 3) - 4 * tau == Q(1, 42))
    verify("summable heights", Q(9, 8) > 1 + kappa)
    verify("frequency trace", Q(17, 20) + Q(1, 40) == Q(7, 8))
    verify("square cap", 2 * (Q(1, 2) + kappa / 4) - (1 + kappa) == -kappa / 2)
    for j in range(100):
        p = 3 + kappa * j / 100
        verify("short moment", Q(2, 3) * (p - 1) < Q(3, 2))
        verify("long moment", p - 3 - kappa < 0)
        h = 1 - kappa * j / 100
        verify("log divisor", 1 - h - kappa < 0)


if __name__ == "__main__":
    intervals()
    trees()
    sources()
    nonnormal()
    mass_marks()
    powers()
    for label in sorted(checks):
        print(label, checks[label])
    print("PASS", sum(checks.values()), "checks")
