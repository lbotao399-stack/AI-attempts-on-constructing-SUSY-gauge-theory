"""Independent finite checks for corrected_ward_ring_jan01.md.

Issue 305, overlap-adjoint-20261205 E15.2/E16.2, 1 January 2027.
Li Botao, operator. OpenAI Codex GPT-6.
Input c0acad9ce14bbab6b79b84128e6fcccfd19fa138.
Only finite multiplicities, rank implications and shell coefficients.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product


def weights(reduced):
    # Each entry is one independent on-shell spin component, with its
    # adjoint index suppressed. Dimensions and spin weights are doubled.
    letters = []
    for n in range(4):
        for w, l, r, charge in ((3, 1, 0, 1), (3, 0, 1, -1),
                                (4, 2, 0, 0), (4, 0, 2, 0)):
            if reduced and (l, r) not in ((1, 0), (0, 2)):
                continue
            if w + 2*n > 10:  # every invariant has a second letter
                continue
            for a in range(-l-n, l+n+1, 2):
                for b in ([r+n] if reduced else range(-r-n, r+n+1, 2)):
                    letters.append((w+2*n, a, b, charge, l, r))
    by_weight = Counter()
    for number in (2, 3, 4):
        # At most four letters. Cap each by the cost of the other letters.
        small = [x for x in letters if x[0] <= 13-3*(number-1)]
        for word in combinations_with_replacement(small, number):
            if sum(x[0] for x in word) > 13:
                continue
            repeats = Counter(word)
            if number == 2:  # delta
                multiplicity = int(word[0] != word[1] or word[0][0] % 2 == 0)
            elif number == 3:  # epsilon
                multiplicity = int(all(k == 1 or x[0] % 2 for x, k in repeats.items()))
            else:
                # At this weight repeated letters can only be fermions.
                # Two repeated exterior factors give one antisymmetrized
                # pairing. For three or more equal slots none remains.
                assert all(k == 1 or x[0] % 2 for x, k in repeats.items())
                multiplicity = {1: 3, 2: 1, 3: 0, 4: 0}[max(repeats.values())]
            by_weight[tuple(map(sum, zip(*word)))[:4]] += multiplicity
    return by_weight


def mult(rows, top, spin, right, charge):
    return sum(m*((a == spin) - (a == spin+2))
               for (w, a, b, d), m in rows.items()
               if w <= top and w % 2 == top % 2 and b == right and (charge-d) % 4 == 0)


def ranks():
    full, red = weights(False), weights(True)

    def chain(top, spin, right, charge):
        dims, cohom, free = [], [], []
        prev = 0
        for shift in range(top-6, -1, -1):
            args = top-shift, spin, right+shift, charge-shift
            d, h = mult(full, *args), mult(red, *args)
            prev = d - h - prev
            assert prev >= 0
            if d:
                dims.append(d)
                cohom.append(h)
                free.append(prev)
        return dims, cohom, free

    scalar = chain(12, 0, 0, 0)
    half = chain(13, 1, 2, 3)
    assert scalar == ([1, 2, 3, 11, 24], [1, 1, 0, 1, 1], [0, 1, 2, 8, 15])
    assert half == ([1, 3, 12, 43], [1, 2, 3, 3], [0, 1, 8, 32])
    assert chain(9, 3, 0, 3) == ([1, 4], [1, 1], [0, 3])
    assert chain(10, 2, 2, 2) == ([2, 7], [2, 3], [0, 4])
    assert mult(full, 7, 0, 3, 3) == 1 and mult(full, 7, 0, 3, 1) == 0
    assert mult(full, 8, 0, 2, 0) - mult(full, 8, 0, 4, 0) == 1

    # Apply the lower bounds obtained in the proof, not evaluations of
    # interacting coefficients. At each slot incoming+outgoing <= dimension.
    dims, _, free = scalar
    candidates = [r for r in product(*(range(a, n+1) for a, n in zip(free, dims)))
                  if all(a+b <= d for a, b, d in zip((0,)+r, r, dims))]
    assert {r[3] for r in candidates if r[0] == 1} == {8, 9}
    assert [r for r in candidates if r[0] == 1 and r[3] >= 9] == [(1, 1, 2, 9, 15)]
    prev = 0
    for d, expected in zip(half[0], (1, 2, 10, 33), strict=True):
        prev = d-prev
        assert prev == expected
    print("PASS: direct adjoint contractions, scalar and spin-1/2 chains, free ranks")


def parity(word):
    return (-1)**sum(a > b for i, b in enumerate(word) for a in word[:i])


def insert(out, word, coefficient):
    if len(set(word)) == len(word):
        out[tuple(sorted(word))] += parity(word)*coefficient


def shell_witnesses():
    # z1 z2^2, epsilon^{21} factored out. Differentiate the product
    # (2 z1 z2 p1 - z2^2 p2)c by the falling-factorial rule.
    def variation(i, j):
        return (2*i*j - j*(j-1)) if j else 0

    # Build p1 Z211 - p2 Z111 with all permutations and Leibniz terms.
    G, Z, out = Counter(), Counter(), Counter()
    for slot, positions, sign in [(1, (2, 1, 1), 1), (2, (1, 1, 1), -1)]:
        for a, b, c in permutations(positions):
            for first in (True, False):
                x = (a,) + ((slot,) if first else ())
                y = (b, c) + (() if first else (slot,))
                insert(G, [(s.count(1), s.count(2)) for s in (x, y)], Fraction(sign, 6))
    for word, value in G.items():
        for k, (i, j) in enumerate(word):
            if j:
                insert(out, word[:k]+((i, j-1),)+word[k+1:], value*variation(i, j))
    insert(Z, ((1, 0), (2, 0)), -4)
    assert out == Z

    # z1 X111 acting on U22, with the left derivative on each odd slot.
    target, result = Counter(), Counter()
    for a, b in product(range(3), repeat=2):
        insert(target, [(a, 1), (a, 2), (b, 1), (b, 2)], -6)
    for u, x in product(permutations(range(3)), repeat=2):
        k = x.index(u[2])
        rest = x[:k] + x[k+1:]
        insert(result, [(u[0], 2), (u[1], 2), (rest[0], 1), (rest[1], 1)],
               parity(u)*parity(x)*(-1)**k)
    assert result == target and len(target) == 3
    print("PASS: cubic and linear shell witnesses with coefficients -4 and -6")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    ranks()
    shell_witnesses()
