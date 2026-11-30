"""Exact plaquette Hessians for the two endpoint rotations and forest rates."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import factorial, prod


def move(site, axis, displacement):
    return tuple(x + (displacement if i == axis else 0) for i, x in enumerate(site))


def mul(q, r):
    a, b, c, d = q
    e, f, g, h = r
    return (a*e - b*f - c*g - d*h, a*f + b*e + c*h - d*g,
            a*g - b*h + c*e + d*f, a*h + b*g - c*f + d*e)


def adj(q):
    return (q[0], -q[1], -q[2], -q[3])


def scale(s, q):
    return tuple(s*x for x in q)


def add(*rows):
    return tuple(sum(column) for column in zip(*rows))


@lru_cache(None)
def link(site, axis):
    seed = sum((3, 11, 17, 31)[i] * x for i, x in enumerate(site)) + axis
    v = tuple((seed + (axis + 2)*k*k + 1) % 7 - 3 for k in (1, 2, 3))
    n = sum(x*x for x in v)
    return tuple(F(x, 1+n) for x in (1-n, *(2*y for y in v)))


def check_plaquettes(j, amplitude):
    x = (0, 0, 0, 0)
    y = move(x, 0, 1)
    generator = (0, 1, 0, 0)
    right_generator = mul(mul(adj(link(x, 0)), generator), link(x, 0))
    # Values give signed angular speed, generator, and side of multiplication.
    edges = {(x, 0): (F(1), generator, "left")}
    for axis in range(1, 4):
        near = amplitude if axis <= j else 0
        behind = move(x, axis, -1)
        outward = adj(link(behind, axis))
        transported = mul(mul(adj(outward), generator), outward)
        edges[behind, 0] = ((1-2*near)*F(1, 6), transported, "left")
        if near:
            for root, gen, weight in ((x, generator, near), (y, right_generator, -near)):
                edges[root, axis] = (weight, gen, "left")
                edges[move(root, axis, -1), axis] = (-weight, gen, "right")
    if j:
        edges[move(x, 0, -1), 0] = (-j*amplitude/3, generator, "right")

    faces = set()
    for site, axis in edges:
        for other in range(4):
            if axis != other:
                pair = tuple(sorted((axis, other)))
                faces.add((site, *pair))
                faces.add((move(site, other, -1), *pair))
    price = 0
    zero = (0, 0, 0, 0)
    for site, first, second in faces:
        oriented = [(site, first, 1), (move(site, first, 1), second, 1),
                    (move(site, second, 1), first, -1), (site, second, -1)]
        values, firsts, seconds = [], [], []
        curl = 0
        for start, axis, orientation in oriented:
            q = link(start, axis)
            speed, gen, side = edges.get((start, axis), (0, generator, "left"))
            curl += orientation * speed
            dq = scale(speed*F(1, 2), mul(gen, q) if side == "left" else mul(q, gen))
            ddq = scale(-speed**2*F(1, 4), q)
            if orientation == -1:
                q, dq, ddq = adj(q), adj(dq), adj(ddq)
            values.append(q)
            firsts.append(dq)
            seconds.append(ddq)
        value, derivative, curvature = (1, 0, 0, 0), zero, zero
        for q, dq, ddq in zip(values, firsts, seconds):
            curvature = add(mul(curvature, q), scale(2, mul(derivative, dq)), mul(value, ddq))
            derivative = add(mul(derivative, q), mul(value, dq))
            value = mul(value, q)
        assert curvature[0] == -curl**2*value[0]*F(1, 4)
        price += curl**2
    return price, len(faces)


def check_rate(weights, coupling, limit, costs):
    count, p, degree = 16, len(weights), 2*sum(weights)
    returns = [F(1)] + [F(0)]*count
    for w in weights:
        returns = [sum(returns[j-i]*F(w**(2*i), factorial(i)**2)
                       for i in range(j+1)) for j in range(count+1)]
    walks = sum(F(factorial(2*j), 2*j*degree**(2*j))*returns[j]
                for j in range(1, count+1))
    ratio = F(weights[0], degree) * prod(1 + 8*coupling/c for c in costs[:p-1])
    z = (ratio-1)/(ratio+1)
    assert 0 < z < 1
    log_lower = 2*sum(z**(2*j+1)/(2*j+1) for j in range(36))
    assert log_lower + walks - 2*coupling*limit*F(sum(weights), p*weights[1]) > F(1, 2000)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    costs = (F(11, 2), F(1199, 240), F(649, 162))
    faces = 0
    for j, u in enumerate((0, F(11, 80), F(11, 54))):
        value, count = check_plaquettes(j, u)
        assert value == costs[j]
        faces += count
    check_rate([7, 5, 5, 5], F(49, 30), F(61, 100), costs)
    check_rate([13, 10, 10], F(12, 5), F(149, 500), costs)
    print(f"{faces} noncommuting quaternion Hessians and both rational rate margins passed.")
