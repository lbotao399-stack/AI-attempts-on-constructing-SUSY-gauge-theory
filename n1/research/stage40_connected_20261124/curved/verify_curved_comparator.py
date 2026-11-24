#!/usr/bin/env python3
"""Exact full-torus audit of the curved relative Wilson comparison.

All 324 fine links, 486 plaquettes, 324 averaging paths, and 244
nonforest integration variables of the side-three torus are retained.
This certificate checks finite algebra and arithmetic, not uniform analysis.
"""
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path
import hashlib
import json

ONE = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
MINUS_ONE = tuple(-x for x in ONE)


def mul(a, b):
    return (
        a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
        a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
        a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
        a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0],
    )


def inv(a):
    return (a[0], -a[1], -a[2], -a[3])


def subtract(a, b):
    return tuple(x-y for x, y in zip(a, b))


def dot(a, b):
    return sum((x*y for x, y in zip(a, b)), Fraction(0))


def shift(x, mu):
    return tuple((v+1) % 3 if j == mu else v for j, v in enumerate(x))


def plaquette(field, x, mu, nu):
    return mul(mul(mul(field[x, mu], field[shift(x, mu), nu]),
                   inv(field[shift(x, nu), mu])), inv(field[x, nu]))


def square_distance(a, b=ONE):
    return 2*(1-dot(a, b))


def exact_lower_sqrt(x):
    """A certified rational lower endpoint, with absolute error < 10^-24."""
    denominator = 10**24
    numerator = isqrt(x.numerator*denominator**2 // x.denominator)
    lower = Fraction(numerator, denominator)
    upper = Fraction(numerator+1, denominator)
    assert lower*lower <= x < upper*upper
    return lower


def rational(a, b, axis):
    q = [Fraction(a, b), Fraction(0), Fraction(0), Fraction(0)]
    q[axis+1] = Fraction(isqrt(b*b-a*a), b)
    assert dot(q, q) == 1
    return tuple(q)


def main():
    sites = list(product(range(3), repeat=4))
    links = [(x, mu) for x in sites for mu in range(4)]
    forest = set()
    for x in sites:
        if any(x):
            mu = max(j for j in range(4) if x[j])
            predecessor = list(x)
            predecessor[mu] -= 1
            forest.add((tuple(predecessor), mu))
    assert len(forest) == 80
    assert len(links)-len(forest) == 244

    coarse = [rational(3, 5, 0), rational(5, 13, 1),
              rational(8, 17, 2), rational(7, 25, 0)]
    reference = {(x, mu): coarse[mu] if x[mu] == 2 else ONE
                 for x, mu in links}
    assert all(reference[e] == ONE for e in forest)
    palette = [ONE, MINUS_ONE, *coarse, *(inv(q) for q in coarse),
               rational(399, 401, 0), rational(399, 401, 1),
               rational(399, 401, 2)]
    plaquettes = [(x, mu, nu) for x in sites
                  for mu in range(4) for nu in range(mu+1, 4)]
    reference_plaquettes = {p: plaquette(reference, *p) for p in plaquettes}
    nonidentity_reference = sum(q != ONE for q in reference_plaquettes.values())
    assert len(plaquettes) == 486
    assert nonidentity_reference == 45  # one commuting coarse orientation

    coarse_action = sum(4*(1-mul(mul(mul(coarse[mu], coarse[nu]),
                                   inv(coarse[mu])), inv(coarse[nu]))[0])
                        for mu in range(4) for nu in range(mu+1, 4))
    reference_action = sum(4*(1-q[0]) for q in reference_plaquettes.values())
    assert reference_action == 9*coarse_action

    cases = []
    for case in range(5):
        field = {}
        for index, (x, mu) in enumerate(links):
            if (x, mu) in forest:
                field[x, mu] = ONE
            elif case == 0:
                field[x, mu] = reference[x, mu]
            elif case == 1:
                field[x, mu] = ONE
            elif case == 2:
                field[x, mu] = mul(reference[x, mu], MINUS_ONE)
            else:
                pick = (index*(2*case+1)+sum((j+1)*x[j] for j in range(4))+mu) % len(palette)
                field[x, mu] = mul(reference[x, mu], palette[pick])
            assert dot(field[x, mu], field[x, mu]) == 1

        action = Fraction(0)
        relative_action = Fraction(0)
        curvature_error = Fraction(0)
        for p in plaquettes:
            up = plaquette(field, *p)
            ep = reference_plaquettes[p]
            relative = mul(inv(ep), up)
            actual_term = 4*(1-up[0])
            reference_term = 4*(1-ep[0])
            relative_term = 4*(1-relative[0])
            error = -4*mul(subtract(ep, ONE), subtract(relative, ONE))[0]
            assert actual_term-reference_term-relative_term == error
            action += actual_term
            relative_action += relative_term
            curvature_error += error
        assert action-reference_action-relative_action == curvature_error

        kernel_lower = Fraction(0)
        path_records = []
        for mu in range(4):
            path_values = []
            for x in sites:
                q = ONE
                position = x
                for _ in range(3):
                    q = mul(q, field[position, mu])
                    position = shift(position, mu)
                assert position == x
                path_values.append(q)
            average = tuple(sum(q[j] for q in path_values)/81 for j in range(4))
            norm_squared = dot(average, average)
            lower = exact_lower_sqrt(norm_squared)
            pairing = dot(coarse[mu], average)
            # V_g >= 4(|M|-q) for every positive g. A rational lower
            # endpoint preserves the direction of this inequality.
            kernel_lower += 4*(lower-pairing)
            path_records.append({"direction": mu,
                                 "paths": len(path_values),
                                 "squared_average_norm": str(norm_squared),
                                 "average_norm_lower": str(lower),
                                 "coarse_pairing": str(pairing)})

        link_distance = sum(square_distance(field[e], reference[e]) for e in links)
        certified_margin = relative_action+kernel_lower-link_distance/Fraction(1704)
        assert certified_margin >= 0
        cases.append({"case": case,
                      "all_links_checked": len(links),
                      "all_plaquette_identities_checked": len(plaquettes),
                      "actual_wilson_action": str(action),
                      "reference_wilson_action": str(reference_action),
                      "relative_wilson_action": str(relative_action),
                      "exact_curvature_error": str(curvature_error),
                      "total_squared_link_distance": str(link_distance),
                      "certified_comparator_coercivity_margin": str(certified_margin),
                      "complete_averages": path_records})

    kernel_majorant = (600*Fraction(1, 480)**2
                       +324000*Fraction(1, 480)**3
                       +5400*Fraction(1, 4)**2*Fraction(1, 480)**2)
    far_bound = 24*960**2+960**3+8*960**4
    assert kernel_majorant == Fraction(43, 6144)
    assert 960**3 < far_bound < 7000000000000
    assert 8*7000000000000+576 == 56000000000576
    result = {
        "scope": "exact finite curved-comparator algebra, no uniform proof claim",
        "input_commit": "d933ca66b78e6840c08e2a54b2b129a1c92a1389",
        "fine_sites": 81, "fine_links": 324, "forest_links": 80,
        "nonforest_links": 244, "fine_plaquettes": 486,
        "nonidentity_reference_plaquettes": nonidentity_reference,
        "field_cases": len(cases), "exact_plaquette_identities": 486*len(cases),
        "complete_paths_per_case": 324,
        "kernel_majorant": str(kernel_majorant),
        "large_angle_kernel_integer_bound": far_bound,
        "global_shift_coefficient": 56000000000576,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "cases": cases,
    }
    target = Path(__file__).with_name("curved_comparator_certificate.json")
    target.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({k: result[k] for k in (
        "fine_links", "nonforest_links", "exact_plaquette_identities",
        "field_cases", "kernel_majorant", "large_angle_kernel_integer_bound")}, indent=2))


if __name__ == "__main__":
    main()
