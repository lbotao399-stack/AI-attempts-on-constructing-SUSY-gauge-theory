"""Exact finite cases for the signed split, resolvent, and SU(2) rounding."""
from fractions import Fraction as Q
from itertools import product


def signed_split():
    cases = tight = 0
    for vacuum, base, e, bad_reading, u, v in product(
        (Q(-1, 3), Q(0), Q(1, 3)), (Q(-2), Q(3)), (Q(1, 4), Q(2, 3)),
        (Q(-5), Q(2)), (-1, 1), (-1, 1),
    ):
        good = 1 - vacuum
        marked = good * (Q(1, 3) * (base + u*e) + Q(2, 3) * (base + v*e))
        bad = vacuum * bad_reading
        price = e + abs(bad) + abs(base)*abs(vacuum) + e*abs(vacuum)
        assert abs(marked + bad - base) <= price
        if vacuum < 0 and abs(marked + bad - base) == price:
            assert abs(marked + bad - base) > price - e*abs(vacuum)
            tight += 1
        cases += 1
    assert tight > 0
    return cases, tight


def mul(a, b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2))
                 for i in range(2))


def sub(a, b):
    return tuple(tuple(x-y for x, y in zip(u, v)) for u, v in zip(a, b))


def inv(matrix):
    (a, b), (c, d) = matrix
    det = a*d-b*c
    return ((Q(d, det), Q(-b, det)), (Q(-c, det), Q(a, det)))


def inf_norm(matrix):
    return max(sum(abs(x) for x in row) for row in matrix)


def resolvents():
    cases = noncommuting = 0
    for i, j, k in product((1, 2, 5), (-2, -1, 1, 3), (-3, -1, 2)):
        d, f = ((i, j), (0, i+2)), ((i+1, 0), (k, i+3))
        x, y = inv(d), inv(f)
        delta = sub(f, d)
        assert sub(x, y) == mul(mul(x, delta), y)
        m = 1 / max(inf_norm(x), inf_norm(y))
        assert inf_norm(sub(x, y)) <= inf_norm(delta)/m**2
        noncommuting += mul(d, f) != mul(f, d)
        cases += 1
    assert noncommuting == cases
    return cases


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def qmul(q, r):
    v, w = q[1:], r[1:]
    return (q[0]*r[0]-dot(v, w),
            *(q[0]*wj+r[0]*vj+cj for vj, wj, cj in zip(v, w, cross(v, w))))


def chord2(p, q):
    return sum((x-y)**2 for x, y in zip(p, q))


def circle(t):
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))


def quaternion_rounding():
    # Unit vector along a non-coordinate maximal anchor and two transverse axes.
    axis = (Q(3, 5), Q(4, 5), 0)
    anchor = (0, *axis)
    axis_cases = center_cases = 0
    for t, tilt, direction in product(
            (Q(-7, 4), Q(-1, 2), Q(0), Q(2)), (Q(0), Q(1, 17), Q(2, 11)),
            ((Q(-4, 5), Q(3, 5), 0), (0, 0, 1))):
        b, axial = circle(t)
        c, perp = circle(tilt)
        rounded = (b, *(axial*x for x in axis))
        candidate = (c*b, *(c*axial*x+perp*y for x, y in zip(axis, direction)))
        assert dot(candidate, candidate) == dot(rounded, rounded) == 1
        assert qmul(anchor, rounded) == qmul(rounded, anchor)
        comm2 = chord2(qmul(anchor, candidate), qmul(candidate, anchor))
        cross_part = cross(axis, candidate[1:])
        assert comm2 == 4*dot(cross_part, cross_part) == 4*perp**2
        # Project the scalar/axial pair and normalize by its exact norm c.
        assert (candidate[0]/c, dot(candidate[1:], axis)/c) == (b, axial)
        assert chord2(candidate, rounded) == 2*(1-c) <= 4*perp**2
        axis_cases += 1
    for t, sign in product((Q(0), Q(1, 101), Q(1, 7)), (-1, 1)):
        c, s = circle(t)
        center = (sign, 0, 0, 0)
        q = (sign*c, *(s*x for x in axis))
        assert dot(q, q) == 1
        assert chord2(q, center) == 2*(1-c) <= 4*s**2
        center_cases += 1
    return axis_cases, center_cases


if __name__ == '__main__':
    trials, attained = signed_split()
    n_axis, n_center = quaternion_rounding()
    print(f'PASS {trials} signed splits, {attained} negative-bad sharp attainments; '
          f'{resolvents()} noncommuting resolvents; '
          f'{n_axis} SU(2) axis roundings, {n_center} center roundings.')
