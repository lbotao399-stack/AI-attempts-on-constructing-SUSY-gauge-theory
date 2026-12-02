#!/usr/bin/env python3
"""Exact finite checks supporting the two complete-cofactor tail proofs.

Uses only the Python standard library and rational arithmetic.  This program
does not evaluate a gauge integral, certify a signed Ward inequality, or
formally verify the analytic proof.  The accompanying notes prove the
arbitrary-degree reconstruction and all-volume geometry separately.

Run next to the two proof notes and the immutable source registry:
  python3 -I -B verify_absolute_cofactor_tail.py --source-cache CACHE
The optional CACHE is a directory containing the registry's sources/ paths.
"""

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from math import comb, factorial
from pathlib import Path


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def legendre_polynomials(maximum_degree):
    polynomials = [[Fraction(1)], [Fraction(0), Fraction(1)]]
    for degree in range(1, maximum_degree):
        following = [Fraction(0)] * (degree + 2)
        for power, coefficient in enumerate(polynomials[degree]):
            following[power + 1] += Fraction(2 * degree + 1, degree + 1) * coefficient
        for power, coefficient in enumerate(polynomials[degree - 1]):
            following[power] -= Fraction(degree, degree + 1) * coefficient
        polynomials.append(following)
    return polynomials[:maximum_degree + 1]


def probability_inner_product(left, right):
    return sum(
        (coefficient_left * coefficient_right / (power_left + power_right + 1)
         for power_left, coefficient_left in enumerate(left)
         for power_right, coefficient_right in enumerate(right)
         if (power_left + power_right) % 2 == 0),
        Fraction(0),
    )


def direct_tensor_weight(maximum_degree):
    return sum(
        (2 * first + 1) * (2 * second + 1) * (2 * third + 1)
        for first in range(maximum_degree + 1)
        for second in range(maximum_degree - first + 1)
        for third in range(maximum_degree - first - second + 1)
    )


def binomial_tensor_weight(maximum_degree):
    return sum(
        comb(3, index) * comb(maximum_degree - index + 6, 6)
        for index in range(4) if maximum_degree >= index
    )


def arctangent_interval(reciprocal, terms):
    """Alternating-series endpoints, exact for 0 < reciprocal < 1."""
    partial = sum(
        (Fraction((-1) ** index, 2 * index + 1) * reciprocal ** (2 * index + 1)
         for index in range(terms)), Fraction(0)
    )
    following = partial + Fraction((-1) ** terms, 2 * terms + 1) * reciprocal ** (2 * terms + 1)
    return min(partial, following), max(partial, following)


def exact_constant_checks():
    # Machin's identity: pi = 16 atan(1/5) - 4 atan(1/239).
    lower_five, upper_five = arctangent_interval(Fraction(1, 5), 8)
    lower_239, upper_239 = arctangent_interval(Fraction(1, 239), 3)
    pi_lower = 16 * lower_five - 4 * upper_239
    pi_upper = 16 * upper_five - 4 * lower_239
    require(Fraction(3) < pi_lower < pi_upper, "pi interval ordering")
    require(pi_upper ** 2 < 10, "pi squared upper bound")
    exponential_upper = sum((Fraction(1, factorial(index)) for index in range(4)), Fraction(0))
    exponential_upper += Fraction(1, 24) / (1 - Fraction(1, 5))
    require(exponential_upper == Fraction(87, 32) < Fraction(25, 9) < 3, "exponential series bound")
    require(6 < Fraction(5, 2) ** 2, "square-root-six bound")
    require(Fraction(1, 3) < Fraction(3, 5) ** 2, "center-even radius bound")
    require(Fraction(243, 128) * Fraction(5, 2) * 10 * 3 == Fraction(18225, 128) < 144,
            "normalized one-link prefactor")
    require(36 * Fraction(5, 2) * 10 * Fraction(5, 3) == 1500, "center-even prefactor")
    require(Fraction(49, 48) ** 3 < Fraction(10, 9), "block Haar factor")
    require(54 * 3 * 10 * Fraction(10, 9) == 1800, "block prefactor")
    require(Fraction(12 ** 3, 32) == 54, "block cube volume factor")
    require(12 ** 2 * 4 * Fraction(49, 48) == 588, "block degree factor")
    require(2 * 553 + Fraction(3, 5) * 190 == 1220, "degree-four reconstruction")
    require(1500 * 1220 * 6 ** 2 == 65880000, "degree-four center-even constant")
    require(1500 * 6 ** 4 * (32 * 11385 + Fraction(3, 5) * 16 * 6084) == 821780121600,
            "degree-eight center-even constant")
    expected = {
        4: (11385, 2753629655040, 2449710955093248000),
        5: (33748, 293848201101312, 4269796490447282995200),
        7: (188224, 2124002364883992576, 8233581450904003065308774400),
        8: (380817, 154703032074384703488, 9795067679916901799819123097600),
        10: (1266265, 666671827263313579868160, 11260829136418462998614196693762048000),
        14: (8122465, 7182660701377865895493616271360, 8634613822509662070041712917591771715068755968000),
    }
    table = []
    for degree, reference in expected.items():
        weight = direct_tensor_weight(2 * degree)
        computed = (weight, 144 * 36 ** degree * weight, 1800 * 588 ** degree * weight)
        require(computed == reference, f"integer constants, degree {degree}")
        table.append({"degree": degree, "weight": weight,
                      "generic_one_link_constant": computed[1], "block_constant": computed[2]})
    return {
        "pi_interval": [str(pi_lower), str(pi_upper)],
        "exponential_upper_bound": str(exponential_upper),
        "generic_constants": table,
        "center_even_constants": [{"degree": 4, "constant": 65880000, "stiffness_power": 2},
                                  {"degree": 8, "constant": 821780121600, "stiffness_power": 4}],
    }


def translated(vertex, direction, period):
    result = list(vertex)
    result[direction] = (result[direction] + 1) % period
    return tuple(result)


def cube_geometry(side):
    """Independently enumerate actual torus links and oriented plaquettes."""
    period = side + 3
    vertices = list(itertools.product(range(period), repeat=4))
    internal_vertices = set(itertools.product(range(side), repeat=4))
    internal_links = {
        (vertex, direction) for vertex in internal_vertices for direction in range(4)
        if translated(vertex, direction, period) in internal_vertices
    }
    incidence = {edge: 0 for edge in internal_links}
    internal_plaquettes = 0
    mixed_plaquettes = 0
    for vertex in vertices:
        for first, second in itertools.combinations(range(4), 2):
            edges = ((vertex, first),
                     (translated(vertex, first, period), second),
                     (translated(vertex, second, period), first),
                     (vertex, second))
            selected = [edge for edge in edges if edge in internal_links]
            if len(selected) == 4:
                internal_plaquettes += 1
            elif selected:
                mixed_plaquettes += 1
            for edge in selected:
                incidence[edge] += 1
    require(len(internal_links) == 4 * (side - 1) * side ** 3, f"cube links, side {side}")
    require(internal_plaquettes == 6 * (side - 1) ** 2 * side ** 2,
            f"cube internal plaquettes, side {side}")
    require(mixed_plaquettes == 24 * (side - 1) * side ** 2,
            f"cube mixed plaquettes, side {side}")
    require(set(incidence.values()) == {6}, f"link incidence, side {side}")
    require(Fraction(2 * mixed_plaquettes, internal_plaquettes) == Fraction(8, side - 1),
            f"boundary action per internal plaquette, side {side}")
    require(Fraction(internal_plaquettes, 2 * len(internal_links)) >= Fraction(3, 8),
            f"density excess per selected link, side {side}")
    return {"cube_side": side, "enumeration_period": period, "selected_links": len(internal_links),
            "internal_plaquettes": internal_plaquettes, "mixed_plaquettes": mixed_plaquettes,
            "link_incidence": 6}


def verify_sources(registry_path, source_cache):
    registry = json.loads(registry_path.read_text(encoding="utf-8"))
    require(len(registry["sources"]) == 6, "immutable source count")
    if source_cache is None:
        return {"status": "not_run", "reason": "--source-cache was not provided"}
    checked = []
    for item in registry["sources"]:
        contents = (source_cache / item["local_path"]).read_bytes()
        blob = b"blob " + str(len(contents)).encode("ascii") + b"\0" + contents
        require(len(contents) == item["bytes"], f"source byte count: {item['local_path']}")
        require(hashlib.sha1(blob).hexdigest() == item["git_blob_sha1"], f"source Git hash: {item['local_path']}")
        require(hashlib.sha256(contents).hexdigest() == item["sha256"], f"source SHA-256: {item['local_path']}")
        checked.append({key: item[key] for key in ("repository_path", "commit", "git_blob_sha1", "sha256", "bytes")})
    return {"status": "pass", "count": len(checked), "sources": checked}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-cache", type=Path)
    arguments = parser.parse_args()
    directory = Path(__file__).resolve().parent
    polynomials = legendre_polynomials(28)
    orthogonality_pairs = 0
    for first, left in enumerate(polynomials):
        require(sum(left) == 1, f"Legendre normalization, degree {first}")
        require(all(coefficient == 0 for power, coefficient in enumerate(left) if (power - first) % 2),
                f"Legendre parity, degree {first}")
        for second in range(first + 1):
            expected = Fraction(1, 2 * first + 1) if first == second else Fraction(0)
            require(probability_inner_product(left, polynomials[second]) == expected,
                    f"Legendre orthogonality, degrees {first}, {second}")
            orthogonality_pairs += 1
    for degree in range(29):
        require(direct_tensor_weight(degree) == binomial_tensor_weight(degree),
                f"tensor reconstruction weight, cutoff {degree}")
    require([direct_tensor_weight(degree) for degree in (3, 4, 7, 8)] == [190, 553, 6084, 11385],
            "center-even cumulative weights")
    require(Fraction(3, 32) + Fraction(3, 32) == Fraction(3, 16), "stiffness budget")
    require(Fraction(3, 8) - Fraction(3, 16) == Fraction(3, 16), "tail exponent budget")
    report = {
        "status": "pass",
        "arithmetic": "Python integers and fractions.Fraction; no floating-point arithmetic",
        "scope": "Finite exact arithmetic, reconstruction weights, cube geometry, and immutable-source bytes",
        "not_certified": ["formal verification of the analytic proof", "a signed gauge integral",
                          "the interacting Ward sign", "a score increase"],
        "score_increment": "0",
        "legendre": {"maximum_degree": 28, "orthogonality_pairs": orthogonality_pairs,
                     "normalizations": len(polynomials), "parity_checks": len(polynomials),
                     "tensor_weight_identities": 29},
        "constants": exact_constant_checks(),
        "cube_geometry": [cube_geometry(side) for side in range(2, 8)],
        "source_integrity": verify_sources(directory / "finite_degree_cofactor_heatbath_sources.json", arguments.source_cache),
    }
    report["artifacts"] = []
    for name in ("finite_degree_cofactor_heatbath.md", "coupled_block_cofactor_tail.md",
                 "finite_degree_cofactor_heatbath_sources.json", Path(__file__).name):
        contents = (directory / name).read_bytes()
        report["artifacts"].append({"path": name, "bytes": len(contents), "sha256": hashlib.sha256(contents).hexdigest()})
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
