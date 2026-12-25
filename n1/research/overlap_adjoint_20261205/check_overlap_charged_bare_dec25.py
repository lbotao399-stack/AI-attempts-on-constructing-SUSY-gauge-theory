"""Integer exterior check of the bare line and open kernel, Issue 305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 2026-12-25.
Python standard library. Run with python3 -I -B -W error.
"""
from itertools import combinations
from math import factorial
from random import Random


def skew(n, rng):
    matrix = [[0] * n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        matrix[i][j] = rng.randint(-3, 3)
        matrix[j][i] = -matrix[i][j]
    return matrix


def multiply(a, b):
    columns = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in columns] for row in a]


def letter(poly, i, contraction):
    """Left multiplication plus the left contraction on increasing words."""
    out = [0] * len(poly)
    for word, value in enumerate(poly):
        if not value:
            continue
        bit = 1 << i
        if not word & bit:
            sign = -1 if (word & (bit - 1)).bit_count() % 2 else 1
            out[word | bit] += sign * value
        sign, remaining = 1, word
        while remaining:
            bit = remaining & -remaining
            out[word ^ bit] += sign * value * contraction[bit.bit_length() - 1]
            remaining ^= bit
            sign = -sign
    return out


def act(poly, a, b):
    out = [0] * len(poly)
    for i, j in combinations(range(len(a)), 2):
        if b[i][j]:
            term = letter(letter(poly, j, a[j]), i, a[i])
            for word, value in enumerate(term):
                out[word] += b[i][j] * value
    return out


def check(a, b):
    # The left side stores k! times the coefficient of t^k.
    n = len(a)
    zero = [[0] * n for _ in range(n)]
    ident = [[int(i == j) for j in range(n)] for i in range(n)]
    direct = [[1] + [0] * ((1 << n) - 1)]
    ab = multiply(a, b)
    power = ident
    logs = []
    for k in range(1, n // 2 + 4):
        direct.append(act(direct[-1], a, b))
        if k > n // 2 and any(direct[-1]):
            raise ArithmeticError("raw X exponential did not terminate")
        # (half trace log)' and (half ell^T t B (1-tAB)^-1 ell)'.
        opened = multiply(b, power)
        power = multiply(power, ab)
        trace = sum(row[i] for i, row in enumerate(power))
        logs.append((-trace, opened))
        # Compare F' and (log RHS)' F. Double to stay over the integers.
        rhs = [0] * (1 << n)
        for j, (scalar, kernel) in enumerate(logs, 1):
            lower = direct[k - j]
            factor = factorial(k - 1) // factorial(k - j)
            pair = act(lower, zero, kernel)
            for word, value in enumerate(lower):
                rhs[word] += factor * (scalar * value + 2 * j * pair[word])
        if rhs != [2 * x for x in direct[-1]]:
            raise ArithmeticError((n, k, a, b))
    return len(logs) * (1 << n)


def main():
    rng = Random(305)
    cases = words = 0
    for n in (2, 4, 6, 8):
        for _ in range(12):
            a, b = skew(n, rng), skew(n, rng)
            for left, right in ((a, b), (b, a)):
                words += check(left, right)
                cases += 1
    # Rational paired plane c=3/5, s=4/5. Use 25 A in the contraction.
    a = [[0] * 4 for _ in range(4)]
    a[0][3] = a[2][1] = 12
    a[3][0] = a[1][2] = -12
    b = [[0] * 4 for _ in range(4)]
    b[0][1] = b[3][2] = 1
    b[1][0] = b[2][3] = -1
    once = act([1] + [0] * 15, a, b)
    if once[0] or act(once, a, b)[0] != 2 * 12**2:
        raise ArithmeticError("paired-plane sign or multiplicity")
    print(f"{cases} ordered matrix pairs, {words} exact coefficient checks")
    print("paired-plane line = 1 + 144 m^2 / 625")


if __name__ == "__main__":
    main()
