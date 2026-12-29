"""Exact tests with independently masked arguments, kernel legs and metric weights."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod, factorial
from random import Random


def check(ok, why):
    if not ok:
        raise ValueError(why)


def exterior_tests():
    # Paired real bases for the positive mixed blocks. A change of
    # basis on the minus sign has put each nonzero block into c I_2.
    # Each kernel column occurs once at the end of the skew array.
    rng = Random(398110)
    rates = [23, 11, 11, 4, 2, 2]
    heights = [0] + sorted(set(rates), reverse=True)
    z = [c for c in rates for _ in range(2)]
    n = len(z)
    evaluated = nonzero = transfers = direct = ties = 0
    for kp, km in product(range(2), repeat=2):
        for bare in (False, True):
            # Four independent spectators and two optionally retained rows.
            # The chiral excess equals the compulsory kernel imbalance.
            signs = [1, -1] + [1] * (2+kp-km) + [-1] * (2+km-kp)
            tail = signs[2:]
            rng.shuffle(tail)
            signs[2:] = tail
            rows = [tuple(rng.randrange(-3, 4) for _ in range(n + 2*(kp if s == 1 else km)))
                    for s in signs]
            legs = tuple((-s-2, i) for s, k in ((1, kp), (-1, km)) for i in range(2*k))
            # The two possible tags of a leg are -3 and -1. No row has
            # a negative tag. A height of None leaves a row unprojected.
            def edge(x, y):
                i, a = x
                j, b = y
                if i < 0:
                    return 0
                u = rows[i]
                if j < 0:
                    return u[n+b] if signs[i] == -j-2 and a in (None, 0) else 0
                if a is not None and b is not None and a != b:
                    return 0
                c = b if a is None else a
                v = rows[j]
                if signs[i] != signs[j]:
                    return signs[i] * sum(t * u[l] * v[l] for l, t in enumerate(z)
                                          if c in (None, t))
                if not bare:
                    return 0
                return sum(u[l]*v[l+1] - u[l+1]*v[l] for l in range(0, len(u), 2)
                           if c in (None, z[l] if l < n else 0))

            @lru_cache(None)
            def pf(seq):
                if not seq:
                    return 1
                if len(seq) % 2:
                    return 0
                value = 0
                for k, y in enumerate(seq[1:], 1):
                    e = edge(seq[0], y)
                    if e:
                        value += (-1)**(k-1) * e * pf(seq[1:k] + seq[k+1:])
                return value

            def word(args):
                return pf(tuple(args) + legs)

            for m in (4, 6):
                # The last two indices, when present, range independently
                # in the full variation. The threshold splits an exact tie.
                r = m // 4 + 1
                D = rates[r-1]
                bound = prod(rates[:r])**2 * prod(sum(map(abs, row)) for row in rows[:m])
                bound *= factorial(m) if bare else 1
                variation = signed = 0
                for labels in product(heights, repeat=m):
                    v = word(enumerate(labels))
                    signed += v
                    variation += abs(v)
                    evaluated += 1
                    if not v:
                        continue
                    nonzero += 1
                    if not bare:
                        for c in heights[1:]:
                            check(sum(s for s, t in zip(signs, labels) if c == t) == 0,
                                  ("positive charge", labels, c))
                        ties += int(labels.count(11) >= 2)
                check(signed == word((i, None) for i in range(m)), ("whole word", signs, m))
                check(variation * D**(2*r-m//2) <= bound, ("spare minor", signs, m))
            if bare:
                continue
            # Compare the charged projector on the discrepancy with a sum
            # of its transfers to the other five slots, including outputs.
            for low in product((0, 11, 23), repeat=3):
                slots = [(0, None), *enumerate(low, 1), (4, None), (5, None)]
                total = word(slots)
                positive = 0
                for c in heights[1:]:
                    terms = []
                    for i, (_, a) in enumerate(slots):
                        t = slots[:]
                        t[i] = (i, c)
                        terms.append(signs[i] * word(t) if a in (None, c) else 0)
                    check(sum(terms) == 0, ("transfer", low, c, terms))
                    positive += terms[0]
                    transfers += 1
                check(word([(0, 0), *slots[1:]]) == total - positive, ("kernel", low))

            for low in product((0, 11, 23), repeat=2):
                rest = [*enumerate(low, 2), (4, None), (5, None)]
                for d in (2, 4):
                    high = (1, d)
                    A = edge((0, None), high) * word(rest)
                    # Expand the *second* position. The sign of the
                    # (1,j) edge in the original zero-based list is (-1)^j.
                    def outputs(c):
                        return sum((-1)**i * edge(high, rest[i]) *
                                   word([(0, c), *rest[:i], *rest[i+1:]]) for i in (2, 3))
                    for c in [None, *heights]:
                        lhs = word([(0, c), high, *rest])
                        rhs = (A if c in (None, d) else 0) + outputs(c)
                        check(lhs == rhs, ("direct", c, d, low, lhs, rhs))
                        direct += int(A != 0)
    check(min(nonzero, transfers, direct, ties) > 0, "vacuous exterior test")
    return evaluated, nonzero, transfers, direct, ties


def tensor_tests():
    rng = Random(6109125)
    # Rows of three orthogonal whole-height pieces, one includes two
    # Hadamard columns. The chosen phases need not split by coordinate.
    V = ((1, 1, 1, 1), (1, -1, 1, -1), (2, 0, -2, 0))
    positions = (0, 1, 3, 8)

    def d(j, k):
        return Q(max(1, abs(positions[j]-positions[k])), 8)

    def price(y):
        return prod(min((d(j, k) for k in y[:i]), default=Q(1)) for i, j in enumerate(y))

    A = max(sum(sum(Q(v[j]**2, 1) / d(j, k)**2 for j in range(4)) /
                sum(x*x for x in v) for v in V) for k in range(4))
    count = 0
    for m in range(1, 5):
        y = list(product(range(4), repeat=m))
        ranks = list(product(range(len(V)), repeat=m))
        weight = {j: price(j) ** 2 for j in y}
        coeff = {c: {j: prod(V[i][k] for i, k in zip(c, j)) for j in y} for c in ranks}
        expected = sum(x*x for row in V for x in row)**m
        for _ in range(16):
            data = {j: rng.randrange(-10, 11) for j in y}
            readings = {c: sum(data[j] * coeff[c][j] for j in y) for c in ranks}
            phase = {c: -1 if readings[c] < 0 else 1 for c in ranks}
            T = {j: sum(phase[c] * coeff[c][j] for c in ranks) for j in y}
            check(sum(t*t for t in T.values()) == expected, ("orthogonality", m))
            total = sum(abs(v) for v in readings.values())
            check(total == sum(T[j]*data[j] for j in y), ("full phase", m))
            weighted = sum(T[j]**2/weight[j] for j in y)
            check(weighted <= expected * factorial(m-1) * A**(m-1), ("slicing", m))
            check(total**2 <= weighted * sum(weight[j] * data[j]**2 for j in y),
                  ("variation", m))
            count += 1
    return count


if __name__ == "__main__":
    n, nz, k, h, t = exterior_tests()
    print(f"PASS {n} masked words ({nz} nonzero), {k} charge transfers, "
          f"{h} nonzero direct-price cases, {t} tied words, {tensor_tests()} weighted tensors")
