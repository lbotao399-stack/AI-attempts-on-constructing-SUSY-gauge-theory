"""Exact staircase plaquette and rooted-cover geometry on periodic tori."""

from itertools import combinations, product


# A signed basis quaternion is ±1, ±i, ±j or ±k, coded as ±1,...,±4.
def mul(u, v):
    s = -1 if (u < 0) != (v < 0) else 1
    a, b = abs(u), abs(v)
    if a == 1 or b == 1:
        return s * max(a, b)
    if a == b:
        return -s
    table = {(2, 3): 4, (3, 4): 2, (4, 2): 3}
    return s * table[(a, b)] if (a, b) in table else -s * table[b, a]


def inverse(q):
    return q if abs(q) == 1 else -q


def shift(x, axis, period):
    return tuple((n + (i == axis)) % period for i, n in enumerate(x))


def link_coarse(b, axis):
    key = sum((i + 1) * b[i] for i in range(4)) + 7 * axis
    return (2, -3, 4, -2, 3, -4, 1)[key % 7]


def frame(b):
    return (-4, 2, 3, 1, -2)[sum((i+3)*x for i,x in enumerate(b)) % 5]


def staircase(x, axis):
    b = tuple(n // 3 for n in x)
    return 1 if x[axis] % 3 != 2 else link_coarse(b, axis)


def plaquette(link, x, mu, nu, period):
    xmu, xnu = shift(x, mu, period), shift(x, nu, period)
    return mul(mul(link(x, mu), link(xmu, nu)),
               mul(inverse(link(xnu, mu)), inverse(link(x, nu))))


def check(side):
    fine_side = side * 3
    count = corner_count = 0
    for x in product(range(fine_side), repeat=4):
        b = tuple(n // 3 for n in x)
        for mu, nu in combinations(range(4), 2):
            if x[mu] % 3 == 2 and x[nu] % 3 == 2:
                expected = plaquette(link_coarse, b, mu, nu, side)
                corner_count += 1
            else:
                expected = 1
            assert plaquette(staircase, x, mu, nu, fine_side) == expected
            count += 1
        for mu in range(4):
            bnext = tuple(n // 3 for n in shift(x, mu, fine_side))
            transformed = mul(mul(frame(b), staircase(x, mu)), inverse(frame(bnext)))
            if bnext == b:
                assert transformed == 1
            else:
                assert transformed == mul(mul(frame(b), link_coarse(b, mu)),
                                          inverse(frame(bnext)))
    for b in product(range(side), repeat=4):
        for mu in range(4):
            x = tuple(3*n for n in b)
            transport = 1
            for _ in range(3):
                transport = mul(transport, staircase(x, mu))
                x = shift(x, mu, fine_side)
            assert transport == link_coarse(b, mu)
    return count, corner_count


if __name__ == "__main__":
    for side in (2, 3):
        total, corners = check(side)
        print(f"coarse side {side}: {total} exact fine plaquettes,"
              f" {corners} coarse-plaquette copies; thin paths and root gauge checked")
