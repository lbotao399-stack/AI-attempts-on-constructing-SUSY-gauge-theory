"""Exact finite controls for the two-ended orbit inequality and raw Haar star identities."""
from fractions import Fraction as F
from itertools import product
from math import prod


def add(p, q):
    return tuple(a + b for a, b in zip(p, q))


def scale(p, v):
    return tuple(a * v for a in p)


def product_q(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def conjugate(p):
    return (p[0], -p[1], -p[2], -p[3])


identity = (1, 0, 0, 0)
zero = (0, 0, 0, 0)
axes = [(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]


def compact(x, y, z):
    d = 1 + x*x + y*y + z*z
    return tuple(F(a, d) for a in (2-d, 2*x, 2*y, 2*z))


def cs(v):
    return (1 + v*v) / (1 - v*v), 2*v / (1 - v*v)


def boost(axis, radius_param):
    c, s = cs(radius_param)
    return scale(identity, c), scale(axis, s)


def cmul(p, q):
    a, b = p
    c, d = q
    return (add(product_q(a, c), scale(product_q(b, d), -1)),
            add(product_q(a, d), product_q(b, c)))


def full_product(*args):
    result = identity, zero
    for item in args:
        result = cmul(result, item)
    return result


def trace_tests():
    count = 0
    for j, k, u, v, p in product(range(3), range(3), range(1, 4), range(1, 4), range(3)):
        x, y, z = F(u, 7), F(v, 8), F(p, 9)
        cx, sx = cs(x)
        cy, sy = cs(y)
        cd, sd = cs(z)
        target = compact(1+j, p-1, -v)
        pred_inv = conjugate(compact(-u, 1+k, p))
        real_trace = product_q(target, pred_inv)[0]
        a, b = axes[j], axes[k]
        left, right = boost(a, x), boost(b, -y)
        value = full_product(left, (target, zero), right, (pred_inv, zero))[0][0]
        pair = full_product((a, zero), (target, zero), (b, zero), (pred_inv, zero))[0][0]
        assert value == cx * cy * real_trace + sx * sy * pair
        pair_budget = cx*cy + sx*sy - 1
        assert abs(value-real_trace) <= pair_budget
        moved = full_product(left, boost(axes[(j+k)%3], z), (target, zero),
                             right, (pred_inv, zero))[0][0]
        assert abs(moved-real_trace) <= pair_budget + (cx+sx)*(cy+sy)*(cd+sd-1)
        count += 1
    return count


def multiply_linear(poly, form):
    out = {}
    for point, value in poly.items():
        for j, coefficient in enumerate(form):
            if coefficient:
                target = list(point)
                target[j] += 1
                key = tuple(target)
                out[key] = out.get(key, 0) + value*coefficient
    return {k: v for k, v in out.items() if v}


def haar_sphere(poly):
    value = F(0)
    for powers, coefficient in poly.items():
        if any(n % 2 for n in powers):
            continue
        half = sum(powers)//2
        # Uniform S^3 even moments: product (1/2)_{k_i} / (2)_{sum k_i}.
        numerator = prod(prod(range(1, n, 2)) for n in powers)
        denominator = (2**half)*prod(range(2, 2+half))
        value += coefficient*F(numerator, denominator)
    return value


def star_tests():
    basis = [identity, *axes]
    count = 0
    for tilt in [(1, 2, -1, 3), (-3, 0, 2, 1), (1, -1, 0, 0)]:
        dot = lambda a, b: sum(x*y for x, y in zip(a, b))
        tangents = [tuple(dot(product_q(a, v), tilt) for v in basis) for a in axes]
        power = {(0, 0, 0, 0): 1}
        for n in range(9):
            twice = multiply_linear(multiply_linear(power, tilt), tilt)
            for j, k in product(range(3), repeat=2):
                pair = multiply_linear(multiply_linear(power, tangents[j]), tangents[k])
                assert (n+1)*haar_sphere(pair) == (j == k)*haar_sphere(twice)
                count += 1
            power = multiply_linear(power, tilt)
    return count


def grid_tests():
    count = 0
    for shape in [(4,4,4,4), (6,4,4,4), (4,6,4,8), (5,5,5,5), (6,4,5,3)]:
        sites = list(product(*(range(n) for n in shape)))
        def shift(x, j, s):
            return tuple((a+s) % n if i == j else a
                         for i, (a, n) in enumerate(zip(x, shape)))
        assert all(len({shift(x, j, s) for j in range(4) for s in [-1,1]}) == 8
                   for x in sites)
        matching = {x for x in sites if all(a % 3 == 0 and a < n-1
                                            for a, n in zip(x, shape))}
        assert all(shift(x,j,s) not in matching for x in matching
                   for j in range(4) for s in [-1,1])
        if all(n % 2 == 0 for n in shape):
            black = {x for x in sites if sum(x) % 2 == 0}
            assert 2*len(black) == len(sites)
            assert all((x in black) != (shift(x,j,1) in black) for x in sites for j in range(4))
        count += 1
    return count


if __name__ == "__main__":
    print(f"PASS {trace_tests()} exact two-ended SU(2) polar and residual-link cases")
    print(f"PASS {star_tests()} exact Haar coefficients for all three star-score axes")
    print(f"PASS {grid_tests()} simple periodic geometry cases")

