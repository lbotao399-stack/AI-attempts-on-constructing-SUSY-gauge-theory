"""Finite algebra checks for the Wilson effective length proof.

OpenAI Codex GPT-6 under Li Botao. Integer and rational arithmetic only.
No bound on an infinite spectrum is inferred from this script.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, factorial, prod
from random import Random

counts = Counter()
rng = Random(20261223270)


def check(name, condition):
    if not condition:
        raise AssertionError((name, counts[name]))
    counts[name] += 1


def cuts():
    for beta in (F(4), F(41, 10), F(721, 109), F(32)):
        start = ceil(216 * beta)

        def step(j):
            return 1 + j / (216 * beta) if j >= start else F(1)

        for k in (start, start + 1, start + 3, start + 99, 2 * start):
            for j in (0, 1, start - 1, k - 1, k):
                for sign in (-1, 1):
                    if j + sign < 0:
                        continue
                    dimension = F(k * (j + sign + 1), (k + 1) * (j + 1))
                    loss = step(k) * (step(j) if sign < 0 else 1 / step(j + 1))
                    check("spin descent", dimension <= 4 and loss <= step(k) ** 2)
                    for n in (8, 9, 16):
                        # Fourth powers avoid rounding the N/4 exponent.
                        gain = (step(k) ** n / (2 * dimension)) ** 4 / loss**n
                        check("weighted gain", gain >= 2**4)
                    if j == 0:
                        check("new site", j + sign == 1 and loss == step(k))

    for bonds in range(1, 5):
        for cap in range(9):
            labels = list(product(range(cap + 1), repeat=bonds))
            size = sum(
                prod((x + 1) ** 2 for x in spins)
                for spins in labels
                if sum(spins) <= cap
            )
            check("label count", size <= (cap + 1) ** (3 * bonds))
            for spins in labels:
                if sum(spins) > cap:
                    continue
                check(
                    "kinetic denominator",
                    prod(factorial(x + 1) for x in spins) <= (cap + 1) ** sum(spins),
                )
                for degree in range(6):
                    check("total degree", 2 * sum(spins) + degree <= 2 * cap + degree)


def static_box():
    # Spanning tree of two joined tori. A tree edge gets the parity
    # of all unpaired descendants. Test the full angular-momentum rule.
    for side in (3, 4, 7, 8):
        sites = list(product(range(2), range(side), range(side)))
        bonds = set()
        parent = {}
        for t, x, y in sites:
            v = t, x, y
            for w in ((1 - t, x, y), (t, (x + 1) % side, y), (t, x, (y + 1) % side)):
                bonds.add(tuple(sorted((v, w))))
            if y:
                parent[v] = t, x, y - 1
            elif x:
                parent[v] = t, x - 1, y
            elif t:
                parent[v] = 0, 0, 0
        check("bond count", len(bonds) == 5 * side**2)
        for cap in range(1, 18):
            labels = {s: rng.randrange(cap + 1) for s in sites}
            if sum(labels.values()) % 2:
                labels[sites[0]] ^= 1
            p = {s: labels[s] % 2 for s in sites}
            active = set()
            for v, w in reversed(parent.items()):
                if p[v]:
                    active.add((w, v))
                    p[w] ^= 1
            check("tree", not p[sites[0]] and active <= bonds)
            base = cap + 4 + cap % 2
            for v in sites:
                values = [base + int(edge in active) for edge in bonds if v in edge]
                check("vertex", len(values) == 5 and (sum(values) + labels[v]) % 2 == 0)
                possible = {0}
                for j in values:
                    possible = {
                        coupled
                        for i in possible
                        for coupled in range(abs(i - j), i + j + 1, 2)
                    }
                check("intertwiner", labels[v] in possible)


def orientation(i, j):
    # Ordered mask i followed by j, with psi_k preceding bar_k at each mode.
    if i & j:
        return 0
    parity = 0
    while i:
        bit = i & -i
        parity ^= (j & (bit - 1)).bit_count() % 2
        i ^= bit
    return 1 - 2 * parity


def wedge(left, right):
    out = Counter()
    for i, x in left.items():
        for j, y in right.items():
            if not i & j:
                out[i | j] += orientation(i, j) * x * y
    return {m: x for m, x in out.items() if x}


def exponential(q, modes):
    ans = Counter({0: 1})
    power = {0: 1}
    for i in range(1, modes + 1):
        power = wedge(power, q)
        ans.update({m: F(x, factorial(i)) for m, x in power.items()})
    return dict(ans)


def coherent():
    # At m=0 the scale sqrt(2*kappa) is 1/2. The signs implement
    # (4)-(6) of signed_pressure_dec12_inputs/source_transfer_theorem.md.
    for modes in range(1, 5):
        full = (1 << (2 * modes)) - 1
        quadratic = {
            (1 << i) | (1 << j): rng.choice((-3, -2, 1, 2, 5))
            for i, j in combinations(range(2 * modes), 2)
        }
        weight = exponential(quadratic, modes)
        cancel = exponential({k: -c for k, c in quadratic.items()}, modes)
        check("inverse Gaussian", wedge(weight, cancel) == {0: 1})
        outer = {}
        for row, col in product(range(1 << modes), repeat=2):
            r, s = row.bit_count(), col.bit_count()
            mask = 0
            value = F((-1) ** (r * (r + 1) // 2 + r * s), 2 ** (r + s))
            for bits, bar in ((row, 0), (col, 1)):
                for k in range(modes):
                    if bits & (1 << k):
                        bit = 1 << (2 * k + bar)
                        value *= orientation(mask, bit)
                        mask |= bit
            outer[row, col] = mask, value
        if modes == 1:
            check(
                "one mode table",
                outer
                == {
                    (0, 0): (0, 1),
                    (0, 1): (2, F(1, 2)),
                    (1, 0): (1, F(-1, 2)),
                    (1, 1): (3, F(1, 4)),
                },
            )
        for unit, (mask, value) in outer.items():
            complement = full ^ mask
            inverse = F(orientation(complement, mask), value)
            source = wedge(cancel, {complement: inverse})
            integrated = wedge(weight, source)
            check(
                "parity",
                all((i.bit_count() - mask.bit_count()) % 2 == 0 for i in source),
            )
            for entry, (bits, c) in outer.items():
                result = (
                    c * integrated.get(full ^ bits, 0) * orientation(full ^ bits, bits)
                )
                check("matrix unit", result == int(unit == entry))


def traces():
    # Even and odd sectors in each of the two center sectors. A block
    # trace with both orientations can vanish, even with maximal norm.
    for length in range(5, 27):
        for x in range(2, length - 1):
            for ev, od in (([7, 6, 1, 0], [7, 5, 2, 1]), ([9, 7, 4, 0], [5, 4, 3, 1])):
                eigen = ev + od
                z2 = sum(t**length for t in eigen)
                z1 = sum(t**length for t in ev) - sum(t**length for t in od)
                check("parity", 0 < z1 <= z2 <= ev[0] ** (length - 1) * sum(eigen))
                check(
                    "odd trace",
                    (z2 - z1) * ev[0] ** length
                    <= 2 * sum(eigen) * od[0] ** (length - 1) * z2,
                )
                entries = {
                    (i, j): rng.randrange(-3, 4)
                    for i, j in product(range(4), repeat=2)
                    if i // 2 == j // 2
                }
                entries[0, 0] = 2
                signal = sum(
                    c * c * od[j] ** (x - 1) * ev[i] ** (length - x - 1)
                    for (i, j), c in entries.items()
                )
                check("lower", signal >= 4 * od[0] ** (length - 2))
                check(
                    "division",
                    signal * ev[0] ** (length - 1) * sum(eigen)
                    >= z1 * 4 * od[0] ** (length - 2),
                )
                if ev[0] == od[0]:
                    reverse = ev[0] ** (x - 1) * od[0] ** (length - x - 1)
                    check(
                        "two way cancellation",
                        od[0] ** (x - 1) * ev[0] ** (length - x - 1) == reverse,
                    )


def translation_average():
    # The Majorana flips give equality for the cross anticommutators.
    for n in range(2, 10):
        a = [rng.randrange(-10, 11) for _ in range(n)]
        for bits in range(1 << n):
            squared = Counter()
            for i, j in product(range(n), repeat=2):
                mid = bits ^ (1 << i)
                sign = (
                    (bits & ((1 << i) - 1)).bit_count()
                    + (mid & ((1 << j) - 1)).bit_count()
                ) % 2
                squared[mid ^ (1 << j)] += (-1) ** sign * a[i] * a[j]
            check("CAR", squared[bits] == sum(c * c for c in a))
            check("cross terms", all(k == bits or not c for k, c in squared.items()))
    # An integer upper bound for log(2+N^3 d_r), at sample fixed
    # constants. Store only an exponent of N, never L_*(N).
    for n in (2**10, 2**12, 2**16, 2**20):
        exponent = 80 + 24 * n
        log_bound = (exponent + 4) * n.bit_length()
        check("log cutoff", log_bound < n * n)
        for c in (1, 17, 103):
            check("step", c * n**7 * log_bound**2 + 1 <= n**12)
        check("radius", exponent + 1 <= 25 * n)
        check("upper exponent", 25 * n + 1 <= 26 * n and 20 < 26 * n)
        check("trace exponent", 4 + 1 < 20 and n**20 // 6 > n**5)


if __name__ == "__main__":
    for test in (cuts, static_box, coherent, traces, translation_average):
        test()
    for name, count in sorted(counts.items()):
        print(f"{name}: {count}")
    print("PASS", sum(counts.values()))
