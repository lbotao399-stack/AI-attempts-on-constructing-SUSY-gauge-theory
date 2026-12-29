"""Finite jump, tag restoration, frequency and interval checks using rational arithmetic."""
from fractions import Fraction as Q
from itertools import product
from math import comb


def check(h, *args):
    if not h:
        raise ValueError(args)


def diffs(f):
    return tuple(b-a for a, b in zip(f, f[1:]+f[:1], strict=True))


def variation(f):
    return sum(map(abs, diffs(f)))


def circles():
    n = 0
    changed = 0
    # Includes jumps across the angular cut and tags that vanish at some angles.
    for v, f in product(product((0, 1, 2), repeat=4), product((-2, 0, 3), repeat=4)):
        z = tuple(a*b for a, b in zip(v, f, strict=True))
        dz = diffs(z)
        lower = min(map(abs, f))
        check(variation(z) <= max(v)*variation(f)
              + (lower+variation(f))*variation(v), v, f)
        for u in product((-1, 1), repeat=4):
            lhs = sum(x*y for x, y in zip(diffs(u), z, strict=True))
            rhs = -sum(x*y for x, y in zip(u[1:]+u[:1], dz, strict=True))
            check(lhs == rhs and abs(lhs) <= variation(z), v, f, u)
            nojump = -sum(u[(i+1) % 4]*v[(i+1) % 4]*df for i, df in enumerate(diffs(f)))
            changed += lhs != nojump
            n += 1
    check(changed > 0)
    return n, changed


def restore():
    # A site choice controls the set of eligible bond choices. Both use reference tags.
    n = 0
    for S, B0, B1 in product((1, 2, 3), repeat=3):
        for z in product((Q(1, 7), 1, 7), repeat=4):
            total = actual = 0
            for s, b in product((0, 1), repeat=2):
                B = (B0, B1)[s]
                w = Q(bool(S & (1 << s)), S.bit_count()) * Q(bool(B & (1 << b)), B.bit_count())
                total += w
                actual += w*z[2*s+b]
            check(total == 1 and Q(1, 7) <= actual <= 7, S, B0, B1, z)
            n += 1
    return n


def tail():
    # Exact head and tail sums before extending the bounds to infinity.
    total = 0
    for K in range(1, 96):
        for price in (Q(1, 8), 1, 19):
            a = Q(1, K**8)
            head = sum(n**4*min(a, Q(price, n)**8) for n in range(1, K+1))
            tail = sum(n**4*min(a, Q(price, n)**8) for n in range(K+1, 3*K+7))
            check(head <= K**5*a and tail <= Q(price**8, K**3))
            total += 1
    return total


def blocks():
    from itertools import combinations
    count = 0
    for n in range(1, 7):
        for k in range(1, 5):
            for r in range(n):
                for marks in combinations(range(n*k), r):
                    occupied = {x//k for x in marks}
                    j = next(j for j in range(n) if j not in occupied)
                    check(all(x < j*k or (j+1)*k <= x for x in marks))
                    count += 1
    check(count == sum(comb(n*k, r) for n in range(1, 7) for k in range(1, 5)
                       for r in range(n)))
    return count


if __name__ == "__main__":
    trials, misses = circles()
    print("PASS", trials, "periodic transposes,", misses, "missed without jumps,",
          restore(), "tag laws,", tail(), "frequency splits,", blocks(), "block choices")
