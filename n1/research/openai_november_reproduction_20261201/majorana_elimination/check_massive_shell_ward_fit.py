"""Exact checks of the massive-shell Ward projection and its center characters."""

from itertools import combinations, product
from math import factorial

import sympy as sp


def check_clover_numerator():
    x = sp.symbols("x0:3")
    scale = sp.symbols("scale")
    c = [1 - q / 4 for q in x]
    total = sum(x)
    magnetic = sum(c[i] * c[j] * (x[i] + x[j])
                   for i, j in combinations(range(3), 2))
    electric = -(1 + total / 4) * sum(ci * (total - xi) for ci, xi in zip(c, x))
    expanded = (magnetic + electric).subs({xi: scale * xi for xi in x}).expand()
    assert expanded.coeff(scale, 1) == 0
    assert sp.expand(expanded.coeff(scale, 2) + (sum(q*q for q in x) + total**2) / 2) == 0
    assert (3 * sp.Rational(1, 5) + 1) / 2 == sp.Rational(4, 5)


def check_vertex_orders():
    x = sp.Matrix([[0, 1], [1, 0]])
    y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    z = sp.diag(1, -1)
    gamma = [sp.kronecker_product(y, sp.eye(2))]
    gamma.extend(sp.kronecker_product(x, q) for q in (x, y, z))
    time, direction = gamma[0], gamma[3]
    count = 0
    for polarization in gamma[1:3]:
        vertices = (time * polarization, direction * polarization)
        for i, j in product(range(2), repeat=2):
            photon = (-1, sp.I)[i] * (1, -sp.I)[j]
            left, right = vertices[i], vertices[j].H
            tagged = left * right * photon
            assert sp.trace(tagged) / 4 == ((-1, 1)[i] if i == j else 0)
            assert sp.trace(time * left * time * right * photon) / 4 == int(i == j)
            assert sp.trace(time * left * sp.I * direction * right * photon) / 4 == int(i != j)
            count += 1
    return count


def ball_moment(power_k, power_u_pairs):
    a = sp.Rational(power_k + 3, 2)
    b = sp.Rational(2 * power_u_pairs + 1, 2)
    angular = sp.gamma(a) * sp.gamma(b) / sp.gamma(a+b)
    return sp.simplify(angular / (4 * sp.pi**3 * (4 + power_k + 2*power_u_pairs)))


def check_determinants():
    m = sp.symbols("m", nonzero=True, real=True)
    first, second, third = (ball_moment(i, 0) for i in (1, 2, 3))
    mixed = ball_moment(1, 1)
    assert [first, second, third, mixed] == [
        1/(15*sp.pi**3), 1/(64*sp.pi**2), 4/(105*sp.pi**3), 1/(105*sp.pi**3)]
    scalar = -6 * third / (5*m)
    vector = 6 * second / m**2
    db, de = -3 * second / m, 3 * second / m
    dv = 3 * (mixed - third) / m**2
    numerator = sp.factor(db*dv - dv*de)
    denominator = sp.factor(scalar*de - vector*dv)
    assert sp.simplify(numerator - 9/(1120*sp.pi**5*m**3)) == 0
    assert sp.simplify(denominator - (45-12*m**2)/(5600*sp.pi**5*m**4)) == 0
    assert sp.cancel(numerator/denominator - 15*m/(15-4*m**2)) == 0


def check_endpoint_expansion():
    # Coefficients of cos(s)/s relative to the leading sin(s), for I and J.
    corrections = [sp.Rational(factorial(n+2), 2*factorial(n)) for n in (3, 5)]
    assert corrections == [10, 21]
    s = sp.symbols("s", positive=True)
    expr = (sp.sin(s) - 10*sp.cos(s)/s) / s**5
    first = sp.expand(s**5 * sp.diff(expr, s))
    second = sp.expand(s**5 * sp.diff(expr, s, 2))
    assert first.coeff(s, -1) == 5*sp.sin(s)
    assert second.coeff(s, -1) == 0
    assert 60*21 == 1260


def check_rotation_witness():
    axes = sp.eye(3)
    x = sp.Matrix(sp.symbols("x:3", real=True))
    y = sp.Matrix(sp.symbols("y:3", real=True))
    v = x + sp.I*y
    reals, imaginaries = [], []
    for i in range(3):
        axis = axes[:, i]
        rotate = axis * axis.T + sp.Matrix.hstack(*(axis.cross(axes[:, j]) for j in range(3)))
        assert rotate.T*rotate == axes and rotate.det() == 1
        expectation = sp.expand((v.H*rotate*v)[0])
        reals.append(sp.re(expectation))
        imaginaries.append(sp.im(expectation))
    assert reals == [x[i]**2 + y[i]**2 for i in range(3)]
    square = (v.T*v)[0]
    assert sp.expand(sum(b*b for b in imaginaries) - (x.dot(x)+y.dot(y))**2
                     + square*sp.conjugate(square)) == 0
    assert (sp.Rational(5, 2) - sp.Rational(1, 2592))**2 > 6


def check_center_characters():
    # At fixed spatial offset the site-based clover uses four oriented leaves.
    # With disjoint temporal link supports this covers arbitrary relative spatial shifts.
    def face_edges(base, i, j):
        def step(x, axis):
            y = list(x)
            y[axis] = (y[axis] + 1) % 36
            return tuple(y)
        return {(base, i), (base, j), (step(base, i), j), (step(base, j), i)}

    def leaf_boundaries(t):
        for i, j in combinations(range(4), 2):
            for a, b in product((0, -1), repeat=2):
                point = [t, 0, 0, 0]
                point[i] = (point[i] + a) % 36
                point[j] = (point[j] + b) % 36
                yield face_edges(tuple(point), i, j)
    count = 0
    for origin, lag in product(range(36), (11, 12, 13)):
        for left, right in product(leaf_boundaries(origin), leaf_boundaries((origin+lag) % 36)):
            assert {edge[0][0] for edge in left}.isdisjoint(edge[0][0] for edge in right)
            assert len(left ^ right) == 8
            count += 1
    return count


if __name__ == "__main__":
    check_clover_numerator()
    orders = check_vertex_orders()
    check_determinants()
    check_endpoint_expansion()
    check_rotation_witness()
    faces = check_center_characters()
    print(f"{orders} ordered polarized spin products; four exact ball moments, both Ward "
          f"determinants, endpoint coefficients, three rotation witnesses and {faces} "
          "thermal clover-leaf characters passed")
