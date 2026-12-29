"""Conjugate odd identities by nonlinear source changes on a six-generator algebra."""
from fractions import Fraction
from functools import cache
from math import factorial


N = 6
BASIS = range(1 << N)
ONE = {0: 1}


def plus(*terms):
    ans = {}
    for t in terms:
        for m, a in t.items():
            ans[m] = ans.get(m, 0) + a
    return {m: a for m, a in ans.items() if a}


def scale(a, t):
    return {m: a * b for m, b in t.items() if a * b}


@cache
def parity(m, n):
    return (-1)**sum((n >> (j + 1)).bit_count() for j in range(N) if m & (1 << j))


def times(*terms):
    ans = ONE
    for t in terms:
        ans = plus(*({m | n: a * b * parity(n, m)}
                     for m, a in ans.items() for n, b in t.items() if not m & n))
    return ans


def var(i):
    return {1 << (i % N): 1}


def sub(t, phi):
    return plus(*(scale(a, times(*(u for i, u in enumerate(phi) if m & 1 << i)))
                  for m, a in t.items()))


def deriv(v, t):
    terms = []
    for m, a in t.items():
        for i in range(N):
            if m & 1 << i:
                others = m ^ (1 << i)
                sign = (-1)**((others & ((1 << i) - 1)).bit_count())
                terms.append(times(v[i], {others: a * sign}))
    return plus(*terms)


def apply(v, b, t):
    return plus(deriv(v, t), scale(-1, times(b, t)))


def check(seed):
    tail = [scale(i - 2 + seed, times(var(i+1), var(i+2), var(i+3))) for i in range(N)]
    phi = [plus(var(i), tail[i]) for i in range(N)]
    r = plus(*(scale(i + seed, times(var(i), var(i+1))) for i in range(N)),
             times(var(2), var(3), var(4), var(5)))
    exp = plus(*(scale(Fraction(1, factorial(j)), times(*([r] * j))) for j in range(4)))

    def change(t):
        return times(exp, sub(t, phi))

    # An odd identity has an even velocity on odd inputs, and an odd number.
    v = [plus(scale(seed - i, ONE), scale(i + 1, times(var(i+2), var(i+4))))
         for i in range(N)]
    b = plus(scale(seed, var(1)), times(var(3), var(5), var(0)))
    vel = [sub(w, phi) for w in v]
    inverse = vel
    for _ in range(3):
        inverse = [plus(w, scale(-1, deriv(inverse, h))) for w, h in zip(vel, tail)]
    if [deriv(inverse, h) for h in phi] != vel:
        raise ValueError("wrong inverse differential")
    scalar = sub(b, phi)
    whole = plus(scalar, deriv(inverse, r))
    missing_scalar = missing_vector = 0
    for m in BASIS:
        word = {m: 1}
        target = change(apply(v, b, word))
        operand = change(word)
        if apply(inverse, whole, operand) != target:
            raise ValueError((seed, m, target))
        missing_scalar += apply(inverse, scalar, operand) != target
        missing_vector += apply(vel, plus(scalar, deriv(vel, r)), operand) != target
    return missing_scalar, missing_vector


def main():
    cases = [check(k) for k in range(-3, 4)]
    if not all(a and b for a, b in cases):
        raise ValueError(cases)
    a, b = map(sum, zip(*cases))
    print(f"PASS {len(cases)*len(BASIS)} odd conjugations, "
          f"{a} detect missing scalar derivative, {b} detect missing inverse")


if __name__ == "__main__":
    main()
