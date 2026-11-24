"""Rational SU(2) test of the trace defect on elementary path interchanges."""

from fractions import Fraction
from itertools import combinations, product


def dot(first, second):
    return sum(lvalue * rvalue for lvalue, rvalue in zip(first, second))


def times(first, second):
    a, b, c, d = first
    x, y, z, w = second
    return (
        a*x - b*y - c*z - d*w, a*y + b*x + c*w - d*z,
        a*z - b*w + c*x + d*y, a*w + b*z - c*y + d*x,
    )


def inverse(q):
    return (q[0], -q[1], -q[2], -q[3])


def rotate(q, vector):
    return times(times(q, (0, *vector)), inverse(q))[1:]


identity = (1, 0, 0, 0)
links = [identity, (-1, 0, 0, 0)]
for axis in range(3):
    for a, b, c in ((3, 4, 5), (5, -12, 13), (-7, 24, 25)):
        quaternion = [Fraction(a, c), 0, 0, 0]
        quaternion[axis + 1] = Fraction(b, c)
        links.append(tuple(quaternion))
links.extend([(Fraction(1, 2),) * 4, (0, 0, 0, 1)])
assert all(dot(q, q) == 1 for q in links)


def step(point, axis):
    result = list(point)
    result[axis] = (result[axis] + 1) % 3
    return tuple(result)


def field(point, direction, pool):
    x, y, z = point
    index = 1 + 2*x + 3*y + 5*z + 7*direction + x*y + z*direction
    return pool[index % len(pool)]


def paths(point, i, j, pool):
    return (
        times(field(point, i, pool), field(step(point, i), j, pool)),
        times(field(point, j, pool), field(step(point, j), i, pool)),
    )


def plaquette(point, i, j, pool):
    direct, swapped = paths(point, i, j, pool)
    return times(direct, inverse(swapped))


checked = nonzero = abelian = 0
for pool in (links, links[:5]):
    for point, (i, j), (mu, nu) in product(
        product(range(3), repeat=3), combinations(range(3), 2), combinations(range(3), 2)
    ):
        direct, swapped = paths(point, i, j, pool)
        filling = times(direct, inverse(swapped))
        first = plaquette(point, mu, nu, pool)[1:]
        second = plaquette(step(step(point, i), j), mu, nu, pool)[1:]
        trace = 2 * (dot(first, rotate(direct, second)) - dot(first, rotate(swapped, second)))
        bound_squared = 16 * dot(first, first) * dot(second, second) * dot(filling[1:], filling[1:])
        assert trace * trace <= bound_squared
        if pool is links:
            checked += 1
            nonzero += bool(trace)
        else:
            assert trace == 0
            abelian += 1
assert nonzero
print(f"{checked} noncommuting tests ({nonzero} nonzero defects); {abelian} exact torus cancellations")
