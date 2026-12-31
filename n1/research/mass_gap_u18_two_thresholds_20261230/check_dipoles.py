"""Exact arithmetic checks of the reflected current panel.

Use Gaussian rationals on a projection with a nontrivial kernel.
The two fits are checked against direct residual vectors and a
separate test of collinearity. No matter content or interacting
lattice estimates can be inferred from the fixtures.
"""

from fractions import Fraction
from itertools import combinations, product
from random import Random


def require(ok, context):
    if not ok:
        raise ArithmeticError(f"dipole panel regression in {context}")


def sub(z, w):
    return z[0] - w[0], z[1] - w[1]


def mul(z, w):
    return z[0]*w[0] - z[1]*w[1], z[0]*w[1] + z[1]*w[0]


def star(z):
    return z[0], -z[1]


def norm(z):
    return z[0]**2 + z[1]**2


def cross(u, v):
    vec = [mul(x, star(y)) for x, y in zip(u, v)]
    return sum(x for x, _ in vec), sum(y for _, y in vec)


def solve(u, v, real):
    """Direct simultaneous equations, including zero columns."""
    zero = (0, 0)
    j = next((i for i, y in enumerate(v) if y != zero), None)
    if j is None:
        return all(x == zero for x in u)
    if real and mul(u[j], star(v[j]))[1] != 0:
        return False
    return all(mul(x, v[j]) == mul(y, u[j]) for x, y in zip(u, v))


def ratio(pair, col, ridge, real):
    denominator = max(0, col) + ridge
    if denominator == 0:
        return (0, 0)
    return (Fraction(pair[0], denominator),
            0 if real else Fraction(pair[1], denominator))


def loss(u, v, ridge, real):
    base, col = sum(map(norm, u)), sum(map(norm, v))
    pair = cross(u, v)
    z = ratio(pair, col, ridge, real)
    value = base - 2*mul(star(z), pair)[0] + norm(z)*col
    literal = sum(norm(sub(x, mul(z, y))) for x, y in zip(u, v))
    require(value == literal, "complex orientation and real restriction")
    return value


def projected(source):
    # Each of 16 rows has three formal coordinates, of which the
    # first two are mixed and the third is invisible to the readings.
    return tuple(z for x, y, _ in source for z in (sub(x, y), sub(y, mul((0, 2), x))))


def check():
    weights = [(l, r) for l, r in product(range(-3, 4), repeat=2) if abs(l)+abs(r) <= 3]
    def eigen(l, r):
        return (-(l+r)) % 8, (l-r) % 8

    require(len({eigen(*w) for w in weights}) == len(weights) == 25, "low weights")
    require(eigen(4, 0) == eigen(0, 4), "aliasing outside the band")
    require(ratio((3, 4), -5, Fraction(1, 2), False) == (6, 8), "finite ridge")
    require(solve([(1, 0)], [(0, 1)], False) and
            not solve([(1, 0)], [(0, 1)], True), "real stress coefficient")
    require(not solve([(1, 0), (2, 0)], [(1, 0)]*2, False), "one common coefficient")

    rng = Random(305)
    def entry():
        return rng.randrange(-4, 5), rng.randrange(-4, 5)

    trials = accepted = degenerate = 0
    for k in range(112):
        z = (entry()[0], 0) if k % 2 == 0 else (entry()[0], 2)
        source = [(entry(), entry(), entry()) for _ in range(16)]
        if k % 7 == 0:
            source = [((0, 0), (0, 0), w) for _, _, w in source]
        target = [(mul(z, x), mul(z, y), entry()) for x, y, _ in source]
        v = projected(source)
        for corrupt in (False, True):
            if corrupt:
                j = rng.randrange(16)
                x, y, w = target[j]
                target[j] = sub(x, (1, 1)), y, w
            u = projected(target)
            for real in (False, True):
                test = solve(u, v, real)
                values = [loss(u, v, d, real) for d in (1, Fraction(1, 17), 0)]
                require(values[0] >= values[1] >= values[2] >= 0, "removing the ridge")
                require((values[2] == 0) == test, "exact fit")
                accepted += test
                degenerate += not any(map(norm, v))
                trials += 1
    require((trials, accepted, degenerate) == (448, 176, 64), "fixture inventory")
    print(f"PASS 25 distinct rotation weights, {trials} column fits, "
          f"{accepted} exact, {degenerate} singular, three ridge parameters")


def add(*values):
    return tuple(map(sum, zip(*values)))


def scale(a, z):
    return a*z[0], a*z[1]


def lc(*indices):
    if len(set(indices)) != 4:
        return 0
    return (-1)**(1 + sum(i > j for i, j in combinations(indices, 2)))


def spin(x):
    """Entries 00, 01, 10, 11 for 1 and minus i times the Pauli matrices."""
    t, a, b, c = x
    neg_i = (0, -1)
    return (add(t, mul(neg_i, c)), sub(mul(neg_i, a), b),
            add(mul(neg_i, a), b), sub(t, mul(neg_i, c)))


def inverse_twice(x):
    a, b, c, d = x
    return add(a, d), mul((0, 1), add(b, c)), sub(c, b), mul((0, 1), sub(a, d))


def check_stress():
    rng = Random(30522)
    r = range(4)
    zero = (0, 0)

    def entry():
        return rng.randrange(-5, 6), rng.randrange(-5, 6)

    require(lc(0, 1, 2, 3) == -1 and lc(1, 2, 3, 0) == 1, "orientation")
    for j in r:
        basis = tuple(((k == j)*1, 0) for k in r)
        require(inverse_twice(spin(basis)) == tuple(scale(2, z) for z in basis), "Pauli frame")

    singular = corrupted = split = 0
    for trial in range(72):
        # H is the commuting pair of derivatives in the shell contraction.
        h = {(i, j, k): entry() for i, j, k in product(r, repeat=3) if i <= j}

        def deriv(i, j, k):
            return h[min(i, j), max(i, j), k]

        one = [[sub(deriv(i, j, i),
                    add(*(deriv(i, k, k) for k in r)) if i == j else zero)
                for j in r] for i in r]
        three = [[add(*(scale(lc(i, j, k, l), deriv(i, k, l))
                         for k, l in product(r, repeat=2))) for j in r] for i in r]
        for j in r:
            for curl in (one, three):
                require(add(*(curl[i][j] for i in r)) == zero, "improvement cancellation")
        b = Fraction((trial % 9) - 4, trial % 5 + 1)
        tensor = [[entry() for _ in r] for _ in r]
        current = tuple(z for row in tensor for z in row)
        # Nested flux is the sum of four current insertions. Recover
        # the stress through the reversed table, including b = 0.
        bracket = tuple(add(*(tensor[i][j] for i in r)) for j in r)
        translate = tuple(scale(b, x) for x in bracket)
        v = current + bracket
        u = tuple(scale(b, x) for x in current) + translate
        require(loss(u, v, 0, True) == 0, "reversed common fit")
        singular += b == 0
        flux = tuple(add(*(scale(b, tensor[i][j]) for i in r)) for j in r)
        require(inverse_twice(flux) == inverse_twice(translate), "translation sign")
        distorted = list(u)
        distorted[16 + trial % 4] = add(distorted[16 + trial % 4], (1, -1))
        require(loss(distorted, v, 0, True) > 0, "one corrupted mixed component")
        corrupted += 1
        other = tuple(scale(b + 1, x) for x in bracket)
        require(loss(u[:16], current, 0, True) == loss(other, bracket, 0, True) == 0 and
                loss(u[:16] + other, v, 0, True) > 0, "independent multipliers")
        split += 1
    require((singular, corrupted, split) == (8, 72, 72), "stress fixture inventory")
    # Independent fits on moving weight spaces need persistence at lower
    # levels. Rescaling the generator makes a fixed defect look arbitrarily small.
    costs = [loss([(Fraction(1, 2**k), 0)], [zero], 0, True) for k in range(20)]
    require(costs[-1] < Fraction(1, 10**10) and min(sum(costs[:k+1]) for k in range(20)) == 1,
            "cumulative weight comparison")
    print(f"PASS 72 stress fixtures including {singular} zero multipliers, "
          f"{corrupted} mixed corruptions and {split} split fits rejected")


if __name__ == "__main__":
    check()
    check_stress()
