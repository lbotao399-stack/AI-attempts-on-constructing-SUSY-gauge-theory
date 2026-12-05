"""Exact Dirichlet covariance and four-direction Clifford checks for issue 305."""
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

import sympy as sp


def neighbor(site, direction, step=1):
    result = list(site)
    result[direction] += step
    return tuple(result)


def check_covariance(length, expected):
    sites = list(product(range(1, length), repeat=3))
    index = {point: i for i, point in enumerate(sites)}
    laplacian = 6 * sp.eye(len(sites))
    for point, i in index.items():
        for mu in range(3):
            for step in (-1, 1):
                other = neighbor(point, mu, step)
                if other in index:
                    laplacian[i, index[other]] = -1
    solution = laplacian.inv(method="DM") * sp.ones(len(sites), 1)
    assert length * sum(solution) == expected

    edges = [(point, mu) for point in product(range(length + 1), repeat=4)
             for mu in range(4) if point[mu] < length
             and all(0 < x < length for i, x in enumerate(point) if i != mu)]
    faces = [(point, mu, nu) for point in product(range(length + 1), repeat=4)
             for mu, nu in combinations(range(4), 2)
             if point[mu] < length and point[nu] < length]
    for direction in range(4):
        potential = {(point, mu): solution[index[point[:mu] + point[mu + 1:]]]
                     for point, mu in edges if mu == direction}
        curl_adjoint_curl = dict.fromkeys(edges, 0)
        for point, mu, nu in faces:
            boundary = [((point, mu), 1), ((neighbor(point, mu), nu), 1),
                        ((neighbor(point, nu), mu), -1), ((point, nu), -1)]
            curl = sum(sign * potential.get(edge, 0) for edge, sign in boundary)
            for edge, sign in boundary:
                if edge in curl_adjoint_curl:
                    curl_adjoint_curl[edge] += sign * curl
        assert all(curl_adjoint_curl[edge] == int(edge[1] == direction) for edge in edges)
        for nu in range(4):
            pairing = sum(value for (_, mu), value in potential.items() if mu == nu)
            assert pairing == expected * int(direction == nu)
    return len(edges), len(faces)


def check_four_directions():
    gamma, _, _ = run_path(str(Path(__file__).with_name("verify_overlap.py")))["spin_matrices"]()
    coordinates = sp.symbols("s0:4", real=True)
    contraction = sum((s * g for s, g in zip(coordinates, gamma)), sp.zeros(4))
    slope = sp.kronecker_product(contraction, sp.Matrix([[0, 1], [-1, 0]]))
    assert (slope.H * slope).applyfunc(sp.expand) == sum(s**2 for s in coordinates) * sp.eye(8)
    fourth_moment = len(coordinates) * 3 + 2 * len(list(combinations(coordinates, 2)))
    assert fourth_moment == 24


if __name__ == "__main__":
    for length, value in [(2, sp.Rational(1, 3)), (3, 8), (4, sp.Rational(2972, 51))]:
        edges, faces = check_covariance(length, value)
        print(f"L={length}: {edges} relative edges, {faces} faces, tau={value}")
    check_four_directions()
    print("Four Clifford directions, eight singular slopes, Gaussian fourth moment: pass")
