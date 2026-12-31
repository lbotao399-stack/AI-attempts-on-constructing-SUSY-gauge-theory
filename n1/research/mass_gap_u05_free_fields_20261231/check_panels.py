"""Exact finite examples of the algebra in Basis, Spectators, Shells and Tests."""

from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random


class Catalogue:
    def __init__(self):
        self.counts = {}
        self.output = sha256()

    def verify(self, title, item, ok):
        if not ok:
            raise ArithmeticError((title, item))
        self.counts[title] = self.counts.get(title, 0) + 1
        self.output.update(repr((title, item)).encode() + b"\n")


def insert(mu, profile):
    a = (mu - 1) % 4
    i = next((j for j, x in enumerate(profile) if x >= a), len(profile))
    return profile[:i] + (a,) + profile[i:]


def profile_checks(log):
    for length in range(8):
        profiles = list(combinations_with_replacement(range(4), length))
        log.verify("count", length, len(profiles) == comb(length + 3, 3))
        for mu in range(4):
            image = {insert(mu, p) for p in profiles}
            log.verify("injective", (length, mu), len(image) == len(profiles))
            for p in profiles:
                t = insert(mu, p)
                log.verify("coordinate", (mu, p, t), t == tuple(sorted(p + ((mu-1) % 4,))))
                for nu in range(4):
                    log.verify("commute", (mu, nu, p),
                               insert(mu, insert(nu, p)) == insert(nu, t))


def rank(a):
    """Read rank by rational row operations. No numerical threshold."""
    if not a:
        return 0
    rows = [list(map(Q, v)) for v in a]
    i = 0
    for j in range(len(a[0])):
        k = next((r for r in range(i, len(a)) if rows[r][j]), None)
        if k is None:
            continue
        rows[i], rows[k] = rows[k], rows[i]
        for r in range(i+1, len(a)):
            if rows[r][j]:
                q = rows[r][j] / rows[i][j]
                rows[r] = [x - q*y for x, y in zip(rows[r], rows[i])]
        i += 1
    return i


def consistent(probes):
    # A row (a_1,...,a_b,c) encodes sum a_j x_j = c. The two
    # rows of one probe are coupled: the same x solves both.
    rows = [row for probe in probes for row in probe]
    return rank(rows) == rank([row[:-1] for row in rows])


def minimal_failure(probes, b):
    for k in range(1, b+2):
        for p in combinations(range(len(probes)), k):
            if not consistent([probes[j] for j in p]):
                return p
    return None


def mix(row, k):
    # Embed one scalar equation into a nonconstant two-component tail.
    return row, tuple(k*x for x in row)


def checks(log):
    for b in range(9):
        probes = [mix(tuple(int(i == j) for j in range(b)) + (0,), i+2)
                  for i in range(b)]
        probes.append(mix((1,)*b + (1,), -1))
        witness = minimal_failure(probes, b)
        log.verify("sharp", (b, witness), witness == tuple(range(b+1)))

    rng = Random(108456)
    for b in range(5):
        for case in range(36):
            def vector(n):
                return tuple(rng.randrange(-3, 4) for _ in range(n))

            def equation():
                row = vector(b)
                return row + (sum(x*y for x, y in zip(row, expected)),)

            expected = vector(b)
            probes = [(equation(), equation()) for _ in range(b+3)]
            if case % 2:
                # A genuine alteration can be absorbed if the remaining
                # probes do not fix that direction.
                a, c = probes[-1]
                probes[-1] = a, c[:-1] + (c[-1] + 1,)
            small = minimal_failure(probes, b)
            joint = consistent(probes)
            log.verify("systems", (b, case, joint, small), joint == (small is None))
            if not case % 2:
                log.verify("planted", (b, case, expected), joint)

    # Relative phases invisible in a growing-cutoff average are still
    # different in the two components of the period tail.
    log.verify("two components", 1, not consistent([((1, 0), (1, 1))]))
    # Individually all rows are possible here. A common coefficient fails.
    a, b = mix((1, 4), 2), mix((1, -1), -3)
    log.verify("shared coefficient", 2, consistent([a]) and consistent([b])
               and not consistent([a, b]))


def vacuum_checks(log):
    for masks in product(range(3), repeat=4):
        # At an empty shell the ordinary insertion has value zero,
        # and the vacuum value is one. A common scalar must be exact.
        tests = all(masks[i] == masks[j] for i, j in product(range(4), repeat=2))
        solutions = [u for u in range(3) if all(z == u for z in masks)]
        log.verify("empty shells", (masks, tests), tests == (len(solutions) == 1))
    # Each mask can pass separately for the empty spectator with its
    # own baseline. Comparing the two constants detects the defect.
    log.verify("single mask insufficient", (2, 3),
               all(any(x == z for z in (2, 3)) for x in (2, 3)) and
               not any(2 == z == 3 for z in (2, 3)))


# Multiplication in an ordered noncommuting algebra. Test functions here
# are monomials, represented by exponents in four coordinate directions.
def matmul(x, y):
    return tuple(tuple(sum(x[i][k]*y[k][j] for k in range(2)) for j in range(2))
                 for i in range(2))


def value(word):
    z = ((1, 0), (0, 1))
    for op, deriv, exponent in word:
        factors = list(exponent)
        c = 1
        for mu in deriv:
            c *= -factors[mu]
            factors[mu] -= 1
        c *= 2**sum(factors) if c else 0
        z = matmul(z, tuple(tuple(c*x for x in row) for row in op))
    return z[0][1] - 2*z[1][0]


def slot_checks(log):
    m = ((1, 2), (3, 4))
    n = ((2, 1), (0, 1))
    log.verify("ordered", (m, n), matmul(m, n) != matmul(n, m))
    reorders = 0
    for length in range(1, 6):
        for ops in product((m, n), repeat=length):
            w = [(a, (j % 4,), (1, 2, 3, 1)) for j, a in enumerate(ops)]
            for j, mu in product(range(length), range(4)):
                a, old, ex = w[j]
                g = tuple(p - int(i == mu) for i, p in enumerate(ex))
                left = w[:j] + [(a, old + (mu,), ex)] + w[j+1:]
                right = w[:j] + [(a, old, g)] + w[j+1:]
                reading = value(left)
                log.verify("slot", (length, ops, j, mu, reading),
                           reading == -ex[mu]*value(right))
                reorders += reading != value(left[j:] + left[:j])
    log.verify("reorders detected", reorders, reorders > 0)
    print("reorders detected", reorders)


if __name__ == "__main__":
    log = Catalogue()
    profile_checks(log)
    checks(log)
    vacuum_checks(log)
    slot_checks(log)
    print("PASS", log.counts)
    print(sum(log.counts.values()), log.output.hexdigest())
