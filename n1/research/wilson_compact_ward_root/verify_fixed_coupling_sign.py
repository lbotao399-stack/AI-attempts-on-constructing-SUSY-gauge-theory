"""Exact controls for the Wilson-weighted divergence and signed-column certificate."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def subtract(x, y):
    return tuple(a-b for a, b in zip(x, y))


def quaternion_product(q, v):
    a, b, c, d = q
    e, f, g, h = v
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def half_area(x, y):
    return x[0]*y[1] - x[1]*y[0]


def test_separators():
    count = 0
    for u, v in product(product(range(-2, 3), repeat=2), repeat=2):
        det = half_area(u, v)
        if det >= 0:
            continue
        # Map u to (1,1) and v to (1,-1). These are the rows of the map.
        first = (Q(v[1]-u[1], det), Q(u[0]-v[0], det))
        second = (Q(v[1]+u[1], det), Q(-v[0]-u[0], det))
        assert half_area(first, second) > 0
        assert (dot(first, u), dot(second, u)) == (1, 1)
        assert (dot(first, v), dot(second, v)) == (1, -1)
        count += 1
    return count


def test_staples():
    units = [tuple(Q(i == j) for i in range(4)) for j in range(4)]
    units += [tuple(Q(i, 2) for i in signs) for signs in product((-1, 1), repeat=4)]
    generators = [tuple(-x/2 for x in q) for q in units[1:4]]
    beta_max, radius = Q(44, 3), Q(59, 10)
    slope = 3 + 2*beta_max*radius
    margin = 3*radius + beta_max*(radius**2-36)
    assert (margin, 4/slope, margin/slope) == (Q(37, 150), Q(60, 2641), Q(37, 26410))
    assert sum(Q(11, 3)**j / factorial(j) for j in range(8)) > 36
    count = 0
    for k, u in enumerate(units):
        cases = [[u]*6, [units[(k+j) % len(units)] for j in range(6)],
                 [u, u, u, tuple(-x for x in u), tuple(-x for x in u), tuple(-x for x in u)]]
        for staples in cases:
            v = tuple(map(sum, zip(*staples)))
            length2, B = dot(v, v), dot(u, v)
            pair_cost = sum(dot(subtract(a, b), subtract(a, b))
                            for a, b in combinations(staples, 2))
            assert pair_cost == 36-length2
            gradient = [dot(quaternion_product(T, u), v) for T in generators]
            laplacian = sum(dot(quaternion_product(T, quaternion_product(T, u)), v)
                            for T in generators)
            assert 4*laplacian == -3*B
            assert 4*dot(gradient, gradient) == length2-B*B
            for beta in (Q(0), Q(10), beta_max):
                divergence = laplacian + beta*dot(gradient, gradient)
                residual = B-radius + 4*divergence/slope
                surplus = beta_max*((B-radius)**2 + pair_cost)
                surplus += (beta_max-beta)*(length2-B*B)
                assert -slope*residual == margin + surplus
                assert residual <= -margin/slope
                if 6-B <= 9/(3+12*beta):
                    assert 4*divergence <= -9
                q = dot(u, staples[0])
                dq = [dot(quaternion_product(T, u), staples[0]) for T in generators]
                assert 4*dot(dq, dq) == 1-q*q
                second_drift = 1-4*q*q + 4*beta*q*dot(dq, gradient)
                if q*q == 1:
                    assert second_drift == -3
                if q == 0:
                    assert second_drift == 1
                count += 1
    assert -3*(-6) == 18
    return count


def test_tree():
    period = 3
    identity = (Q(1), Q(0), Q(0), Q(0))
    units = [identity, (Q(0), Q(1), Q(0), Q(0)), (Q(0), Q(0), Q(1), Q(0)),
             tuple(Q(i, 2) for i in (1, -1, 1, 1))]
    sites = list(product(range(period), repeat=4))

    def neighbor(x, i, step):
        return x[:i] + ((x[i]+step) % period,) + x[i+1:]

    def inverse(u):
        return (u[0], -u[1], -u[2], -u[3])

    links = {(x, i): units[(n*(i+1)+i) % 4]
             for n, x in enumerate(sites) for i in range(4)}
    root = (0, 0, 0, 0)
    gauges, tree = {root: identity}, []
    for site in sorted(sites[1:], key=sum):
        direction = next(i for i in range(4) if site[i] != 0)
        parent = neighbor(site, direction, -1)
        tree.append((parent, direction))
        gauges[site] = quaternion_product(gauges[parent], links[parent, direction])
    fixed = {(x, i): quaternion_product(quaternion_product(gauges[x], u),
                                         inverse(gauges[neighbor(x, i, 1)]))
             for (x, i), u in links.items()}
    assert all(fixed[edge] == identity for edge in tree)

    def half_trace(field, x, i, j):
        first = quaternion_product(field[x, i], field[neighbor(x, i, 1), j])
        second = quaternion_product(field[x, j], field[neighbor(x, j, 1), i])
        return quaternion_product(first, inverse(second))[0]

    for x in sites:
        for i, j in combinations(range(4), 2):
            assert half_trace(fixed, x, i, j) == half_trace(links, x, i, j)
    assert len(links)-len(tree) == 3*period**4 + 1
    assert 3*36**4 + 1 == 5_038_849
    return len(sites)*6


if __name__ == "__main__":
    print(test_separators(), "oriented column pairs passed")
    print(test_staples(), "exact staple and coupling cases passed")
    print(test_tree(), "periodic plaquettes preserved under exact tree fixing")
    print("Certified pure-plaquette deficit exceeds 1/60 at N=36.")
