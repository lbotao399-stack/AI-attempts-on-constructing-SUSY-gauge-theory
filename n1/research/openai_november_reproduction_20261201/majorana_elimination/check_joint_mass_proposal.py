"""Rational finite-space replay for the common sea and signed Ward proposals."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def det(u, v):
    return u[0]*v[1] - u[1]*v[0]


def check_interpolation():
    masses = tuple(F(i, 4) for i in range(-4, 5))
    mu = (F(1, 6), F(1, 3), F(1, 2))
    values = {m: (m*m+2*m-1, m*m+m/2, m*m-3*m+1) for m in masses}
    norm = {m: dot(mu, map(abs, values[m])) for m in masses}

    def volume(nodes):
        return prod(v-u for u, v in combinations(nodes, 2)) / prod(norm[u] for u in nodes)

    nodes = max(combinations(masses, 3), key=volume)
    h = tuple(sum(abs(values[u][i])/norm[u] for u in nodes) / len(nodes)
              for i in range(len(mu)))
    assert dot(mu, h) == 1
    for m in masses:
        coefficients = []
        for j, u in enumerate(nodes):
            basis = prod((m-v)/(u-v) for v in nodes if v != u)
            coefficient = basis * norm[u]/norm[m]
            replaced = (*nodes[:j], m, *nodes[j+1:])
            assert abs(coefficient) <= 1 and coefficient == volume(replaced)/volume(nodes)
            coefficients.append(coefficient)
        density = [v/norm[m] for v in values[m]]
        for i, value in enumerate(density):
            assert value == dot(coefficients, (values[u][i]/norm[u] for u in nodes))
            assert abs(value) <= len(nodes)*h[i]
        assert dot(mu, (value**2/weight for value, weight in zip(density, h))) <= len(nodes)


def check_signed_basis():
    mu = (F(1, 6), F(1, 3), F(1, 2))
    field = (-2, 1, 3)
    sites = range(len(mu))

    def evaluate(v):
        return [v[0]+v[1]*x for x in field]

    def norm(v):
        return dot(mu, map(abs, evaluate(v)))

    facets = []
    for signs in product((-1, 1), repeat=len(mu)):
        weighted = [s*w for s, w in zip(signs, mu)]
        facets.append((sum(weighted), dot(weighted, field)))
    vertices = set()
    for u, v in combinations(facets, 2):
        area = det(u, v)
        if area:
            point = ((v[1]-u[1])/area, (u[0]-v[0])/area)
            if norm(point) <= 1:
                vertices.add(point)
    assert len(vertices) == 6
    f, g = max(combinations(sorted(vertices), 2), key=lambda pair: abs(det(*pair)))
    area = det(f, g)
    h = [(abs(s)+abs(t))/2 for s, t in zip(evaluate(f), evaluate(g))]
    assert dot(mu, h) == 1 and min(h) >= F(1, 2)
    for v in vertices:
        a, b = det(v, g)/area, det(f, v)/area
        assert max(abs(a), abs(b)) <= 1
        assert tuple(a*x+b*y for x, y in zip(f, g)) == v
        assert all(abs(value) <= 2*d for value, d in zip(evaluate(v), h))

    # An exchange-symmetric, indefinite, non-degenerate contrast in the tensor span.
    kernel = [[2 + field[i] + field[j] - 2*field[i]*field[j] for j in sites] for i in sites]
    total_variation = dot(mu, (dot(mu, map(abs, row)) for row in kernel))
    theta = dot(mu, (dot(mu, row) for row in kernel))
    law = [p*d for p, d in zip(mu, h)]
    reading = [[kernel[i][j]/(h[i]*h[j]) for j in sites] for i in sites]
    assert all(abs(value) <= 4*total_variation for row in reading for value in row)

    # Full joint enumeration of four independent fields, n=2 per group.
    mean = variance = F(0)
    for i, k, j, l in product(sites, repeat=4):
        value = (reading[i][j]+reading[i][l]+reading[k][j]+reading[k][l])/4
        probability = law[i]*law[k]*law[j]*law[l]
        mean += probability * value
        variance += probability * (value-theta)**2
    assert mean == theta and theta != 0
    pair_variance = dot(law, (dot(law, ((y-theta)**2 for y in row)) for row in reading))
    shared_variance = dot(law, ((dot(law, row)-theta)**2 for row in reading))
    assert variance == (pair_variance+2*shared_variance)/4
    assert 0 < variance <= (8*total_variation**2-3*theta**2)/4


def check_absolute_polynomial():
    for trials in range(1, 17):
        for value in (F(i, 10) for i in range(-10, 11)):
            prob = (1+value)/2
            estimate = sum(F(abs(2*k-trials), trials)*comb(trials, k)
                           * prob**k * (1-prob)**(trials-k) for k in range(trials+1))
            assert 0 <= estimate-abs(value)
            assert (estimate-abs(value))**2 <= (1-value**2)/trials


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_interpolation()
    check_signed_basis()
    check_absolute_polynomial()
    print("Nine physical mass interpolants, six unit-ball vertices, 81 two-group draws,"
          " and 336 binomial absolute-value bounds passed.")
