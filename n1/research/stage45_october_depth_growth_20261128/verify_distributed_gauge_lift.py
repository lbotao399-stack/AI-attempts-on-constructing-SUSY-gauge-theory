"""Exact rational checks for a tensor edge lift and its staircase control."""

from fractions import Fraction
from itertools import combinations, product

D = 4
COARSE = 2
M = 3
FINE = COARSE * M
PAIR = tuple(combinations(range(D), 2))
COARSE_SITES = tuple(product(range(COARSE), repeat=D))
FINE_SITES = tuple(product(range(FINE), repeat=D))
IDENTITY = (1, 0, 0, 0)


def shift(x, axis, extent):
    return tuple((v + int(i == axis)) % extent for i, v in enumerate(x))


def coarse_scalar(x):
    return sum((j+1)*(q+1)**(j+1) for j, q in enumerate(x)) % 19 - 9


def coarse_edge(x, direction):
    return sum((j+1)*(q+direction+1)**(j+2) for j, q in enumerate(x)) % 23 - 11


def diff(field, x, axis, extent, *args):
    return field(shift(x, axis, extent), *args) - field(x, *args)


def gradient(x, axis):
    return diff(coarse_scalar, x, axis, COARSE)


def curl(field, x, a, b, extent):
    return diff(field, x, a, extent, b) - diff(field, x, b, extent, a)


def interpolate(field, x, directions):
    base = [q // M for q in x]
    transverse = tuple(i for i in range(D) if i not in directions)
    residual = [q % M for q in x]
    total = 0
    for bits in product((0, 1), repeat=len(transverse)):
        site = base.copy()
        weight = 1
        for direction, bit in zip(transverse, bits):
            site[direction] = (base[direction] + bit) % COARSE
            weight *= residual[direction] if bit else M - residual[direction]
        total += weight * field(tuple(site), *directions)
    # Each transverse interpolation and edge/face scaling gives 1/M.
    return Fraction(total, M**D)


def qmul(a, b):
    s, x, y, z = a
    t, u, v, w = b
    return (s*t-x*u-y*v-z*w, s*u+x*t+y*w-z*v,
            s*v-x*w+y*t+z*u, s*w+x*v-y*u+z*t)


def qinverse(a):
    return a[0], -a[1], -a[2], -a[3]


def coarse_link(x, direction):
    axis = (direction + sum((j+1)*q for j, q in enumerate(x))) % D
    sign = (-1)**(sum(x)+direction)
    return tuple(sign * int(i == axis) for i in range(D))


def stair(x, direction):
    if x[direction] % M != M-1:
        return IDENTITY
    return coarse_link(tuple(q // M for q in x), direction)


def price(link, x, a, b, extent):
    qa = link(x, a)
    qb = link(shift(x, a, extent), b)
    qc = qinverse(link(shift(x, b, extent), a))
    qd = qinverse(link(x, b))
    return 1 - qmul(qmul(qmul(qa,qb),qc),qd)[0]


def main():
    linear = {(x,a): interpolate(coarse_edge, x, (a,))
              for x,a in product(FINE_SITES, range(D))}
    linear_scalar = {x: interpolate(coarse_scalar, x, ()) for x in FINE_SITES}
    for x,a in product(FINE_SITES, range(D)):
        assert diff(linear_scalar.__getitem__, x, a, FINE) == interpolate(
            gradient, x, (a,)
        )
    field = lambda x,a: linear[x,a]
    coarse_curl = lambda x,a,b: curl(coarse_edge, x, a, b, COARSE)

    norm_fine = Fraction(0)
    for x,(a,b) in product(FINE_SITES, PAIR):
        measured = curl(field, x, a, b, FINE)
        assert measured == interpolate(coarse_curl, x, (a,b))
        norm_fine += measured**2
    norm_coarse = sum(coarse_curl(x,a,b)**2 for x,(a,b) in product(COARSE_SITES, PAIR))
    assert norm_fine <= norm_coarse and norm_coarse > 0

    for x,a in product(COARSE_SITES, range(D)):
        site = tuple(M*q for q in x)
        total = 0
        for _ in range(M):
            total += field(site, a)
            site = shift(site, a, FINE)
        assert total == coarse_edge(x,a)

    action_coarse = sum(price(coarse_link,x,a,b,COARSE)
                        for x,(a,b) in product(COARSE_SITES, PAIR))
    action_fine = sum(price(stair,x,a,b,FINE)
                      for x,(a,b) in product(FINE_SITES, PAIR))
    assert action_fine == M*M*action_coarse and action_coarse > 0
    print(f"{len(FINE_SITES)*D} gradients, {len(FINE_SITES)*len(PAIR)} curls "
          f"and {len(COARSE_SITES)*D} thin transports agree exactly.")
    print(f"Distributed curl square {norm_fine} <= {norm_coarse}.")
    print(f"Noncommuting staircase action {action_fine} = {M*M} * {action_coarse}.")


if __name__ == "__main__":
    main()
