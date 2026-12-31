"""Exact arithmetic checks of the reflected current panel.

Use Gaussian rationals on a projection with a nontrivial kernel.
The two fits are checked against direct residual vectors and a
separate test of collinearity. No matter content or interacting
lattice estimates can be inferred from the fixtures.
"""

from fractions import Fraction
from itertools import product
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


if __name__ == "__main__":
    check()
