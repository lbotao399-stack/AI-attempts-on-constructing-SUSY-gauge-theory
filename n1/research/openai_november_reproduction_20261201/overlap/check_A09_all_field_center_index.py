"""Exact constants and noncommuting signed cube controls for the overlap index comparison."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod

ONE = (1, 0, 0, 0)


def mul(q, r):
    a, b, c, d = q
    x, y, z, w = r
    return (a*x-b*y-c*z-d*w, a*y+b*x+c*w-d*z,
            a*z-b*w+c*x+d*y, a*w+b*z-c*y+d*x)


def inverse(q):
    return (q[0], *(-x for x in q[1:]))


def sign(s, q):
    return tuple(s*x for x in q)


def word(edges):
    result = ONE
    for edge in edges:
        result = mul(result, edge)
    return result


def rotor(axis, size):
    t = F(1, size)
    vector = [F(0)] * 3
    vector[axis] = 2*t/(1+t*t)
    return ((1-t*t)/(1+t*t), *vector)


def cube_checks():
    # Four distinct vertex frames; no axial gauge is assumed at the upper face.
    frames = [rotor(i % 3, 9+i) for i in range(4)]
    children = [rotor(i % 3, 4000+i) for i in range(4)]
    edges = [rotor((i+1) % 3, 2000+i) for i in range(4)]
    assert mul(children[0], children[1]) != mul(children[1], children[0])
    for sign_bottom, *mixed in product((-1, 1), repeat=5):
        bottom = [sign(sign_bottom, edges[0]), *edges[1:]]
        layers = [[mul(word([children[i]]*k), bottom[i]) for i in range(4)]
                  for k in range(4)]
        top = [sign(mixed[i], word((inverse(frames[i]), layers[3][i], frames[(i+1) % 4])))
               for i in range(4)]
        sign_top = sign_bottom * prod(mixed)
        assert sign(sign_top, word(top)) == sign(sign_bottom,
                word((inverse(frames[0]), word(layers[3]), frames[0])))
        for k in range(3):
            for i in range(4):
                following = layers[k+1][i] if k < 2 else word(
                    (frames[i], top[i], inverse(frames[(i+1) % 4])))
                correction = 1 if k < 2 else mixed[i]
                assert sign(correction, mul(following, inverse(layers[k][i]))) == children[i]
        for layer in layers:
            p = sign(sign_bottom, word(layer))
            assert word((p, inverse(p))) == ONE
            assert 2*(1-p[0]) < F(1, 100)**2


def constants():
    h = F(1, 119)
    H = h / (1 - 12*h)
    assert H == F(1, 107) < F(1, 100)
    # asin(x) <= x/sqrt(1-x^2) and the square of the desired initial bound.
    assert F(4, 240**2-1) < h*h
    assert F(1, 9) + 6*h/(1-12*h)**2 < F(1, 5)
    assert 1-60*H > (8*H)**2
    assert (1+2*H)**3 * H < 1
    e = 2*h / 5**12
    assert e < F(1, 240) and 5184*60*10*e < F(1, 100)
    # Keep the six independent face budgets for each directional split.
    faces = list(combinations(range(4), 2))
    angles = dict.fromkeys(faces, h)
    for axis in range(4):
        before = max(angles.values())
        assert before <= H
        angles = {face: a/3 if axis in face else a+3*before**2 for face, a in angles.items()}
    assert max(angles.values()) < h/5
    for bits in product((0, 1), repeat=6):
        def square(x):
            return 2*(x[0]*x[5]-x[1]*x[4]+x[2]*x[3])
        for shifted in range(6):
            other = list(bits)
            other[shifted] += 2
            assert (square(bits)-square(other)) % 4 == 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable the exact assertions.')
    constants()
    cube_checks()
    print('Trisection constants, 32 signed noncommuting cubes and 64 center classes passed.')
