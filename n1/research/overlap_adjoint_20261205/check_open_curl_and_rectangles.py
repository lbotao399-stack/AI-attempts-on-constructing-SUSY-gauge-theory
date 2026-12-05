"""Exact open curl and periodic Wilson-current checks for issue 305."""
from fractions import Fraction
from itertools import combinations, product

from sympy import Matrix, eye, zeros


def shift(site, axis):
    target = list(site)
    target[axis] += 1
    return tuple(target)


def check_box(shape):
    sites = list(product(*(range(n) for n in shape)))
    edges = [(s, mu) for s in sites for mu in range(len(shape))
             if s[mu] + 1 < shape[mu]]
    tree = set()
    for s in sites[1:]:
        mu = max(i for i, coordinate in enumerate(s) if coordinate)
        parent = list(s)
        parent[mu] -= 1
        tree.add((tuple(parent), mu))
    off_tree = [edge for edge in edges if edge not in tree]
    index = {edge: i for i, edge in enumerate(off_tree)}
    rows = []
    for s in sites:
        for mu, nu in combinations(range(len(shape)), 2):
            if s[mu] + 1 == shape[mu] or s[nu] + 1 == shape[nu]:
                continue
            row = [0] * len(off_tree)
            for edge, sign in [((s, mu), 1), ((shift(s, mu), nu), 1),
                               ((shift(s, nu), mu), -1), ((s, nu), -1)]:
                if edge in index:
                    row[index[edge]] += sign
            rows.append(row)
    curl = Matrix(rows)
    gram = curl.T * curl
    assert len(off_tree) == len(edges) - len(sites) + 1
    determinant = gram.det(method="domain-ge")
    assert determinant > 0
    # Path Laplacian eigenvalues for the chosen exact rectangular boxes.
    spectra = {2: (0, 2), 3: (0, 1, 3)}
    product_formula = Fraction(len(sites))
    for values in product(*(spectra[n] for n in shape)):
        if any(values):
            positive_axes = sum(value > 0 for value in values)
            product_formula *= Fraction(sum(values))**(positive_axes - 2)
    assert determinant == product_formula
    # A boundary Gaussian penalty on up to three real edge coordinates.
    count = min(3, len(off_tree))
    restriction = zeros(count, len(off_tree))
    for i in range(count):
        restriction[i, i] = 1
    covariance = restriction * gram.inv(method="DM") * restriction.T
    tilted = gram + 7 * restriction.T * restriction
    assert tilted.det(method="domain-ge") == determinant * (eye(count) + 7 * covariance).det()
    return len(off_tree)


ROOTS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def geometric_squared(momentum, length):
    terms = [ROOTS[(momentum * step) % 4] for step in range(length)]
    return sum(x for x, _ in terms)**2 + sum(y for _, y in terms)**2


def chord_squared(momentum, length):
    x, y = ROOTS[(momentum * length) % 4]
    return (1 - x)**2 + y**2


def check_rectangle(width, duration):
    exact = Fraction()
    timeless = Fraction()
    correction = Fraction()
    for k in product(range(4), repeat=4):
        spatial = sum(chord_squared(i, 1) for i in k[:3])
        temporal = chord_squared(k[3], 1)
        if not spatial + temporal:
            continue
        spatial_current = geometric_squared(k[0], width) * chord_squared(k[3], duration)
        temporal_current = geometric_squared(k[3], duration) * chord_squared(k[0], width)
        exact += Fraction(spatial_current + temporal_current,
                          duration * 4**4 * (spatial + temporal))
        if spatial:
            timeless += Fraction(chord_squared(k[0], width), 4**4 * spatial)
            correction -= Fraction(temporal_current * temporal,
                                   duration * 4**4 * spatial * (spatial + temporal))
        correction += Fraction(spatial_current, duration * 4**4 * (spatial + temporal))
    assert exact == timeless + correction
    weight = [Fraction(geometric_squared(k, duration), 4 * duration) for k in range(4)]
    assert sum(weight) == 1
    assert sum(w * chord_squared(k, 1) for k, w in enumerate(weight)) == Fraction(2, duration)
    if width == duration == 1:
        assert exact == Fraction(1, 2) * (1 - Fraction(1, 4**4))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    ranks = [check_box(shape) for shape in [(2, 2), (2, 2, 2), (2, 2, 2, 2), (2, 3, 2, 2)]]
    for width in range(1, 5):
        for duration in range(1, 4):
            check_rectangle(width, duration)
    print("Open curl ranks, product determinants and marginal determinant identities verified:", ranks)
    print("12 periodic rectangles verified at all 256 momenta, including the plaquette variance.")
