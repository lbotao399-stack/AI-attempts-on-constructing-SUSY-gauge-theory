"""Finite CAR checks of the contact subtraction with arbitrary right vectors.

Direct row action uses Gaussian integers. There is no heat evolution,
Monte Carlo approximation or floating point tolerance in this test.
"""

from functools import cache
from itertools import permutations, product


def require(p, error):
    if not p:
        raise RuntimeError(error)


def add(x, y, coeff=1):
    out = x.copy()
    for k, v in y.items():
        out[k] = out.get(k, 0) + coeff * v
        if not out[k]:
            del out[k]
    return out


def step(row, i, which="full"):
    """Bra times i (annihilator + J creator). The low two spins start filled."""
    out = {}
    for j, raised, r in [(i, False, 1j), (i ^ 1, True, 1j * (-1)**(i % 2))]:
        centered = (i % 4 < 2) == raised
        if which != "full" and (which == "center") != centered:
            continue
        bit = 1 << j
        for m, v in row.items():
            if bool(m & bit) == raised:
                sign = (-1)**(m % bit).bit_count()
                out = add(out, {m ^ bit: sign * r * v})
    return out


def read(row, q, which="full"):
    for i in q:
        row = step(row, i, which)
    return row


# The charge matrix -J gamma5, kept independent of step.
C = [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]]


@cache
def order(q, bug=""):
    if not q:
        return {(): 1}
    i, *tail = q
    out = {(i, *l): v for l, v in order(q[1:], bug).items()}
    for j, b in enumerate(tail):
        if i // 4 != b // 4 and bug != "site":
            continue
        z = C[i % 4][b % 4]
        if z and bug != "omit":
            sign = 1 if bug == "parity" else (-1)**j
            drop = q[1:j+1] + q[j+2:]
            out = add(out, order(drop, bug), sign * z * (1 if bug == "sign" else -1))
    return out


def apply(row, poly):
    out = {}
    for word, coeff in poly.items():
        out = add(out, read(row, word), coeff)
    return out


def wick(row, word):
    if not word:
        return row
    i, tail = word[0], word[1:]
    return add(wick(step(row, i, "surplus"), tail),
               step(wick(row, tail), i, "center"), (-1)**len(tail))


def words(start, size, depth):
    return [w for k in range(depth + 1) for w in product(range(start, start+size), repeat=k)]


def main():
    basis, bra, split = 0, 0, 0
    misses = dict.fromkeys(["omit", "site", "sign", "parity"], 0)
    for start, size, depth, filled in [(0, 4, 5, 3), (0, 8, 4, 51)]:
        vac = {filled: 1}
        for w in words(start, size, depth):
            p = order(w)
            if size == 4:
                for m in range(16):
                    row = {m: 1}
                    require(apply(row, p) == wick(row, w), (w, m))
                    basis += 1
            expected = read(vac, w, "center")
            require(apply(vac, p) == expected, w)
            bra += 1
            for bug in misses:
                misses[bug] += int(apply(vac, order(w, bug)) != expected)
    for l, r in product(words(0, 4, 3), words(4, 4, 3)):
        p = order(l+r)
        q = {a+b: i*j for a, i in order(l).items() for b, j in order(r).items()}
        require(p == q, (l, r))
        split += 1
    # The split at a single site would miss a contraction.
    require(order((0, 1)) != {(0, 1): 1}, "vacuous contact correction")
    # Four spin choices, three independent colors and all six permutations.
    for b, j in product(["center", "full"], range(4)):
        v = {819: 1}
        straight = read(v, (j, 4+j, 8+j), b)
        require(straight, "vanishing triple")
        for q in permutations((j, 4+j, 8+j)):
            sign = (-1)**sum(a > c for x, a in enumerate(q) for c in q[x+1:])
            require(not add(straight, read(v, q, b), -sign), q)
    require(min(misses.values()) > 0, misses)
    print(f"PASS {basis} operator rows, {bra} vacuum rows, {split} disjoint packets, 48 triples")
    print("Negative controls " + ", ".join(f"{k} {v}" for k, v in misses.items()))


if __name__ == "__main__":
    main()
