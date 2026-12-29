"""Exact finite checks of the mixed deletion in Contacts (2)."""
from functools import lru_cache
from itertools import product


def check(cond, label):
    if not cond:
        raise AssertionError(label)


def combine(*terms):
    out = {}
    for c, vec in terms:
        for m, a in vec.items():
            out[m] = out.get(m, 0) + c * a
    return {m: z for m, z in out.items() if z}


@lru_cache(None)
def signed(a, b):
    if a & b:
        return 0
    inversions = sum((a >> (i + 1)).bit_count() for i in range(N) if (b >> i) & 1)
    return (-1) ** inversions


def multiply(u, v):
    out = {}
    for a, x in u.items():
        for b, y in v.items():
            out[a | b] = out.get(a | b, 0) + x * y * signed(a, b)
    return {m: z for m, z in out.items() if z}


def delete(i, u):
    bit = 1 << i
    return {m ^ bit: (-1) ** ((bit - 1) & m).bit_count() * v
            for m, v in u.items() if m & bit}


N = 6
DIM = 1 << N
# Skew coefficients and linear rows with integral values.
H = [[(i - j) * (i * j + 3) for j in range(N)] for i in range(N)]
DX = [{1 << j: (i + 1) * (j + 2) - (j % 2) for j in range(N)} for i in range(N)]


def first(u):
    return combine(*[(-1, multiply(DX[i], delete(i, u))) for i in range(N)])


def second(u):
    # Antisymmetry cancels the factor 1/2.
    return combine(*[(H[i][j], delete(i, delete(j, u)))
                     for i in range(N) for j in range(i)])


def cross(u, v):
    return combine(*[(H[i][j], multiply(delete(i, u), delete(j, v)))
                     for i in range(N) for j in range(N)])


def generator(v):
    return combine((1, first(v)), (1, second(v)))


def exercise():
    odd = nonzero = zero = 0
    basis = [{i: 1} for i in range(DIM)]
    derivatives = [generator(u) for u in basis]
    check(second({3: 1}) == {0: H[1][0]}, "left derivative orientation")
    for a, b in product(range(DIM), repeat=2):
        u, v = basis[a], basis[b]
        p = (-1) ** a.bit_count()
        cross_term = cross(u, v)
        actual = generator(multiply(u, v))
        separate = combine((1, multiply(derivatives[a], v)),
                           (1, multiply(u, derivatives[b])))
        check(actual == combine((1, separate), (p, cross_term)), (a, b))
        if cross_term:
            nonzero += 1
            check(actual != separate, "missing mixed deletion")
            if p < 0:
                odd += 1
                check(actual != combine((1, separate), (1, cross_term)), "wrong mixed sign")
        if a & b and cross_term:
            zero += 1
            check(not actual and separate, "cancellation on a repeated letter")
    check(nonzero and odd and zero, "no sensitivity")
    return DIM ** 2, nonzero, odd, zero


def ordered():
    checks = 0
    # Adjacent source crossings, including deletions of a pair with fixed order.
    for a, b, c in product(range(16), repeat=3):
        u, v, w = ({k: 1} for k in (a, b, c))
        lhs = multiply(multiply(u, v), w)
        rhs = multiply(u, multiply(v, w))
        check(lhs == rhs, "associativity")
        sign = (-1) ** (a.bit_count() * b.bit_count())
        check(multiply(u, v) == combine((sign, multiply(v, u))), "graded exchange")
        for i in range(4):
            dx = delete(i, multiply(u, v))
            check(dx == combine((1, multiply(delete(i, u), v)),
                                ((-1) ** a.bit_count(), multiply(u, delete(i, v)))),
                  ("left", a, b, i))
        checks += 1
    return checks


if __name__ == "__main__":
    print("PASS mixed, detected omissions, wrong signs, zero words", *exercise(),
          "ordered triples", ordered())
