"""The seven free values on the time axis. Rational Wick recursion and colour reduction."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


# The free propagator is gamma_0 C^{-1} / (t_i - t_j)^3 after
# distributing pi^2 to each bilinear. C = diag(-J,J).
J = ((0, 1), (-1, 0))
word = (0, 1, 2, 3)
pairs = ((0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2))


def entry(a, b):
    i, colour, spin = a
    j, other, tau = b
    if colour != other or i % 2 == j % 2:
        return 0
    return Q((1 if i % 2 else -1) * J[spin][tau], (i - j) ** 3)


@lru_cache(None)
def pf(letters):
    if not letters:
        return Q(1)
    return sum(((-1)**(j - 1) * entry(letters[0], letters[j])
                * pf(letters[1:j] + letters[j+1:]) for j in range(1, len(letters))
                if entry(letters[0], letters[j])), Q(0))


def require(condition, what):
    if not condition:
        raise SystemExit("FAIL " + str(what))


def evaluate(sites):
    total = Q(0)
    for colors in product(range(3), repeat=len(sites)):
        letters = tuple((i, a, s) for i, a in zip(sites, colors) for s in (0, 1))
        # Evaluate the full antisymmetric sum with the 1/2 in each insertion.
        full = Q(0)
        for order in product((0, 1), repeat=len(sites)):
            ordered = tuple(letters[2*j+(s ^ flip)]
                            for j, flip in enumerate(order) for s in (0, 1))
            sign = (-1)**(sum(order) + sum(i % 2 == 0 for i in sites))
            full += sign * pf(ordered) / 2**len(sites)
        if len(sites) == 4:
            a, b, c, d = colors
            direct = int(a == b and c == d)
            crossed = int(a == d and c == b)
            predicted = (direct + Q(crossed, 27))**2
        else:
            i, j = sites
            predicted = Q(int(colors[0] == colors[1] and i % 2 != j % 2), (i - j)**6)
        require(full == predicted, (sites, colors, full, predicted))
        total += full
    return total


def main():
    legs = tuple(product(range(4), range(3), range(2)))
    for a, b in product(legs, repeat=2):
        require(entry(a, b) == -entry(b, a), (a, b))
    v = [evaluate(s) for s in (word, *pairs)]
    require(v == [Q(748, 81), 3, 3, 0, 0, Q(1, 243), 3], v)
    connected = v[0] - sum(v[j]*v[j+1] for j in (1, 3, 5))
    require(connected == Q(2, 9), connected)
    print("PASS 576 covariance pairs, 81 four-field and 54 two-field colour assignments")
    print("ordered readings", *v)
    print("connected", connected)


if __name__ == "__main__":
    main()
