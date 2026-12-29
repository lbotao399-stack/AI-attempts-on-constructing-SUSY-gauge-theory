"""Exhaust exposed-layer counts and the one-member projection over real rotations."""
from itertools import product
from random import Random


def check(ok, why):
    if not ok:
        raise ValueError(why)


def intervals(word):
    covers = {}
    for i in range(len(word)):
        seen = 0
        for j in range(i, len(word)):
            seen |= word[j]
            covers[i, j+1] = seen
    return covers


def exposed(word, delay):
    """Boolean dynamic programming over all consecutive blocks."""
    covers = intervals(word)
    n = len(word)
    hidden = set()
    for letters in set(covers.values())-{0}:
        left = [0]*(n+1)
        right = [0]*(n+1)
        for i in range(n+1):
            for j in range(i):
                if covers[j, i] == letters:
                    left[i] = max(left[i], 1+left[j])
        for i in reversed(range(n+1)):
            for j in range(i+1, n+1):
                if covers[i, j] == letters:
                    right[i] = max(right[i], 1+right[j])
        for (i, j), c in covers.items():
            if c == letters and min(left[i], right[j]) >= delay:
                hidden.update(range(i, j))
    return {i for i, w in enumerate(word) if w and i not in hidden}


def direct(word, delay):
    from itertools import combinations
    hidden = set()
    table = intervals(word)
    for ends in combinations(range(len(word)+1), 2*delay+2):
        blocks = {table[a, b] for a, b in zip(ends, ends[1:])}
        if len(blocks) == 1 and 0 not in blocks:
            hidden.update(range(ends[delay], ends[delay+1]))
    return {i for i, w in enumerate(word) if w and i not in hidden}


def sharp(rank, delay):
    if not rank:
        return ()
    base = sharp(rank-1, delay)
    return (base+(1 << (rank-1),))*(2*delay)+base


def count():
    cases = 0
    for delay in (1, 2):
        for n in range(7):
            for word in product(range(4), repeat=n):
                marked = exposed(word, delay)
                check(marked == direct(word, delay), (word, delay))
                check(len(marked) < (2*delay+1)**2, "exposed count")
                cases += 1
    rng = Random(605921)
    for _ in range(200):
        n = rng.randrange(8, 31)
        word = tuple(rng.randrange(8) for _ in range(n))
        for delay in (1, 2, 3):
            check(len(exposed(word, delay)) < (2*delay+1)**3, "three types")
            cases += 1
    tight = 0
    for rank in (1, 2, 3):
        for delay in (1, 2, 3):
            word = sharp(rank, delay)
            check(len(exposed(word, delay)) == (2*delay+1)**rank-1, "sharp count")
            tight += 1
    return cases, tight


# The four diagonal rotations and the three real infinitesimal generators.
rotations = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))


def epsilon(a, b, c):
    return 0 if len({a, b, c}) < 3 else 1 if (a-b) % 3 == 2 else -1


def sandwiches():
    # Restrict the simultaneous projection to the half-turn subgroup.
    # On a tensor basis the numerator of this average is 0 or 4.
    # The full SU(2) invariant projector factors through this one.
    checks = 0
    live = 0
    for k in range(1, 6):
        basis = list(product(range(3), repeat=k))
        diag = {word: sum(product_sign(g, word) for g in rotations) for word in basis}
        check(set(diag.values()) <= {0, 4}, "half turns")
        for x in basis:
            live += int(diag[x] != 0)
            for pos in range(k):
                for a in range(3):
                    for b in range(3):
                        old = x[pos]
                        y = x[:pos]+(b,)+x[pos+1:]
                        c = epsilon(a, old, b)
                        check(diag[x]*c*diag[y] == 0, ("sandwich", x, pos, a, b))
                        checks += 1
    check(live > 20, "nonzero projectors")
    return checks, live


def product_sign(g, word):
    result = 1
    for j in word:
        result *= g[j]
    return result


if __name__ == "__main__":
    n, k = count()
    tests, live = sandwiches()
    print(f"PASS {n} layer systems, {k} sharp cardinalities, {tests} generator entries "
          f"({live} nonzero projection weights)")
