"""Exact finite checks for the rooted curvature derivative and entropy normalization."""

from fractions import Fraction
from itertools import permutations, product
from math import lcm


def multiply(x, y):
    s, a, b, c = x
    t, d, e, f = y
    return (s*t-a*d-b*e-c*f, s*d+a*t+b*f-c*e,
            s*e+b*t+c*d-a*f, s*f+c*t+a*e-b*d)


def conjugate(x):
    s, a, b, c = x
    return (s, -a, -b, -c)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def product_derivative(x, y):
    value, derivative = x
    other, change = y
    return multiply(value, other), add(multiply(derivative, other),
                                       multiply(value, change))


def check_root_transport():
    one, zero = (1, 0, 0, 0), (0, 0, 0, 0)
    basis = [(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    rotations = [tuple(Fraction(x, a) for x in q) for a, q in [
        (5, (3, 4, 0, 0)), (13, (5, 0, 12, 0)), (17, (8, 0, 0, 15))]]
    count = 0
    for order, signs in product(permutations(range(3)), product((-1, 1), repeat=3)):
        word, expected = (one, zero), zero
        for i in order:
            h = rotations[i]
            dh = multiply(h, basis[(i+1) % 3])
            tangent = tuple(signs[i]*x for x in basis[i])
            leaf = product_derivative((h, dh), (one, tangent))
            leaf = product_derivative(leaf, (conjugate(h), conjugate(dh)))
            word = product_derivative(word, leaf)
            expected = add(expected, multiply(multiply(h, tangent), conjugate(h)))
        assert word == (one, expected)
        for axis in basis:
            action = product_derivative(word, (axis, zero))
            action = product_derivative(action, (one, conjugate(word[1])))
            assert action == (axis, add(multiply(expected, axis),
                                        multiply(axis, conjugate(expected))))
            count += 1
    return count


def normalization(mu, weight):
    return sum(p*w for p, w in zip(mu, weight))


def check_entropy_identity():
    # Two skew pairs, including a negative oriented Pfaffian and a zero pair.
    first = (1, 2, -3, 0)
    second = (2, 2, 2, 2)
    regular_first = (1, 2, 5, 4)  # Last two pairs tilted by 4i.
    vacuum = [abs(a*b) for a, b in zip(first, second)]
    regular = [a*b for a, b in zip(regular_first, second)]
    cofactor = [max(abs(a), abs(b)) for a, b in zip(first, second)]
    assert first[2]*second[2] < 0 and vacuum[3] == 0 < cofactor[3]
    assert all(p <= r and p <= 9*f and f <= r
               for p, f, r in zip(vacuum, cofactor, regular))
    count = 0
    for masses in product(range(1, 4), repeat=4):
        mu = [Fraction(a, sum(masses)) for a in masses]
        # On the first two configurations the analytic reference is unmodified.
        admissible = sum(mu[:2])
        conditional = [p/admissible for p in mu[:2]]
        d = lcm(*(p.denominator for p in conditional))
        lower = admissible**d
        for p, w in zip(conditional, regular):
            lower *= w**int(d*p)
        assert normalization(mu, vacuum)**d >= lower
        for weight in (vacuum, regular, cofactor):
            z = normalization(mu, weight)
            nu = [p*w/z for p, w in zip(mu, weight)]
            d = lcm(*(p.denominator for p in nu))
            entropy, expectation, upper = Fraction(1), Fraction(1), Fraction(1)
            for p, q, w, r in zip(mu, nu, weight, regular):
                if q:
                    n = int(d*q)
                    entropy *= (q/p)**n
                    expectation *= w**n
                    upper *= r**n
            assert 1 <= entropy and entropy*z**d == expectation <= upper
            count += 1
    return count


if __name__ == "__main__":
    print(f"{check_root_transport()} rooted adjoint derivatives, "
          f"{check_entropy_identity()} tilted entropy identities")
