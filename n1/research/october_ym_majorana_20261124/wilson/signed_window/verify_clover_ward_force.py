"""Replay compact plaquette identities in the free group of directed lattice links."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations


def shifted(x, axis, count):
    return tuple(n + (count if j == axis else 0) for j, n in enumerate(x))


def inverse(word):
    return tuple((edge, -sign) for edge, sign in reversed(word))


def reduced(word):
    stack = []
    for edge, sign in word:
        if stack and stack[-1] == (edge, -sign):
            stack.pop()
        else:
            stack.append((edge, sign))
    return tuple(stack)


def path(x, steps):
    result = []
    for axis, sign in steps:
        end = shifted(x, axis, sign)
        edge = (x if sign == 1 else end, axis)
        result.append((edge, sign))
        x = end
    return tuple(result)


def combination(*terms):
    result = Counter()
    for coefficient, entries in terms:
        for word, value in entries.items():
            result[word] += coefficient * value
    return Counter({word: value for word, value in result.items() if value})


def field(word):
    # The common factor 1/2 of the elementary anti-Hermitian projection cancels.
    return Counter({word: 1, inverse(word): -1})


def transported(x, axis, sign, entries):
    link = path(x, [(axis, sign)])
    return Counter({reduced(link + word + inverse(link)): value for word, value in entries.items()})


def clover(x, mu, nu):
    steps = [(mu, 1), (nu, 1), (mu, -1), (nu, -1)]
    return combination(*[(Fraction(1, 4), field(path(x, steps[i:] + steps[:i])))
                         for i in range(4)])


def action_derivative(x, nu, mu):
    result = []
    first, second = sorted((mu, nu))
    steps = [(first, 1), (second, 1), (first, -1), (second, -1)]
    for i in (-1, 0):
        for j in (-1, 0):
            word = path(shifted(shifted(x, mu, i), nu, j), steps)
            for pos, (edge, sign) in enumerate(word):
                if edge != (x, nu):
                    continue
                # X(U)=T U and X(U^-1)=-U^-1 T: cyclically bring T to the front.
                start = pos if sign == 1 else pos + 1
                result.append((sign, field(word[start:] + word[:start])))
    assert len(result) == 2
    return combination(*result)


def endpoint_force(x, nu, mu):
    back = shifted(x, nu, -1)
    return combination((Fraction(-1, 2), action_derivative(x, nu, mu)),
                       (Fraction(-1, 2), transported(x, nu, -1, action_derivative(back, nu, mu))))


def translated(fun, x, axis, sign):
    return transported(x, axis, sign, fun(shifted(x, axis, sign)))


def linearized(entries):
    result = Counter()
    for word, value in entries.items():
        for edge, sign in word:
            result[edge] += value * sign
    return Counter({edge: n for edge, n in result.items() if n})


def main():
    x = (0, 0, 0, 0)
    for mu, nu in permutations(range(4), 2):
        def f(y):
            return clover(y, mu, nu)

        def e(y):
            return endpoint_force(y, nu, mu)

        twice_derivative = combination((1, translated(f, x, mu, 1)), (-1, translated(f, x, mu, -1)))
        smoothed = combination((Fraction(1, 2), translated(e, x, mu, 1)), (1, e(x)),
                               (Fraction(1, 2), translated(e, x, mu, -1)))
        assert twice_derivative == smoothed
    for triple in combinations(range(4), 3):
        cyclic = []
        for pos in range(3):
            mu, nu, rho = triple[pos:] + triple[:pos]

            def oriented_face(y):
                return clover(y, nu, rho)

            cyclic.extend([(1, translated(oriented_face, x, mu, 1)),
                           (-1, translated(oriented_face, x, mu, -1))])
        assert not linearized(combination(*cyclic))
    print("12 compact force identities and 4 full linearized Bianchi identities passed.")


if __name__ == "__main__":
    main()
