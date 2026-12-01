#!/usr/bin/env python3
"""Exact finite controls for gap_decay_and_calendar.md (stdlib only).

The analytic proof establishes the uniform operator statements. This program
checks its non-Abelian path identities and congestion, full spin-color test
vectors, Gram identities, and the exact thermal mass-calendar obstruction.
It does not certify arbitrary effective inputs or an interacting RG flow.
"""

import argparse
import hashlib
import itertools
import json
import math
from fractions import Fraction as F
from pathlib import Path


def mat_identity():
    return tuple(tuple(F(i == j) for j in range(3)) for i in range(3))


I = mat_identity()
ZERO = tuple(tuple(F(0) for _ in range(3)) for _ in range(3))
POINTS = tuple(itertools.product((-1, 0, 1), repeat=4))
ORDERS = tuple(itertools.permutations(range(4)))
ROOT = (0, 0, 0, 0)


def transpose(a):
    return tuple(zip(*a))


def multiply(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(3))
                       for j in range(3)) for i in range(3))


def plus(a, b):
    return tuple(tuple(a[i][j] + b[i][j] for j in range(3))
                 for i in range(3))


def minus(a, b):
    return plus(a, scale(b, -1))


def scale(a, f):
    return tuple(tuple(f * v for v in row) for row in a)


def apply(a, v):
    # Each color row has all four independent spin coordinates.
    return tuple(tuple(sum(a[i][k] * v[k][s] for k in range(3))
                       for s in range(4)) for i in range(3))


def vplus(a, b):
    return tuple(tuple(a[i][s] + b[i][s] for s in range(4))
                 for i in range(3))


def vminus(a, b):
    return tuple(tuple(a[i][s] - b[i][s] for s in range(4))
                 for i in range(3))


def vscale(a, f):
    return tuple(tuple(f * x for x in row) for row in a)


def norm2(a):
    return sum(x*x for row in a for x in row)


def determinant(a):
    n = len(a)
    if not n:
        return F(1)
    return sum((-1)**j * a[0][j] * determinant(
        tuple(tuple(row[k] for k in range(n) if k != j)
              for row in a[1:])) for j in range(n))


def principal_minors(a):
    return [determinant(tuple(tuple(a[i][j] for j in ix) for i in ix))
            for size in (1, 2, 3)
            for ix in itertools.combinations(range(3), size)]


def rotation(axis):
    # Ad of SU(2) quaternion (3/5, 4 e_axis/5).
    c, s = F(-7, 25), F(24, 25)
    b = [[F(i == j) for j in range(3)] for i in range(3)]
    i, j = (axis+1) % 3, (axis+2) % 3
    b[i][i], b[i][j], b[j][i], b[j][j] = c, -s, s, c
    result = tuple(tuple(row) for row in b)
    assert multiply(result, transpose(result)) == I
    assert determinant(result) == 1
    return result


ROTATIONS = tuple(rotation(a) for a in range(3))


def shift(x, axis, step):
    y = list(x)
    y[axis] += step
    return tuple(y)


def positive_link(x, axis):
    # Deterministic noncommuting exact compact links on the full 3^4 torus.
    code = sum((i+1)*(x[i]+1) for i in range(4)) + 2*axis
    a = I if code % 5 == 0 else ROTATIONS[code % 3]
    # Thermal seam at coordinate -1 (i.e. N_0-1 in representatives 0,1,2).
    return scale(a, -1) if axis == 0 and x[0] == -1 else a


def edge_transport(x, axis, sign):
    if sign == 1:
        return positive_link(x, axis)
    return transpose(positive_link(shift(x, axis, -1), axis))


def path(endpoint, order):
    x, total, edges = ROOT, I, []
    for axis in order:
        if endpoint[axis] == 0:
            continue
        sign = endpoint[axis]
        y = shift(x, axis, sign)
        w = edge_transport(x, axis, sign)
        edge = (x, axis) if sign == 1 else (y, axis)
        edges.append((x, y, total, w, edge))
        total = multiply(total, w)
        x = y
    assert x == endpoint
    return total, tuple(edges)


def check_paths_and_gram():
    all_paths, means, congestion = {}, {}, {}
    unique_paths = 0
    for x in POINTS:
        active = tuple(mu for mu in range(4) if x[mu])
        paths = [path(x, order) for order in itertools.permutations(active)]
        unique_paths += len(paths)
        all_paths[x] = paths
        mean = ZERO
        for w, edges in paths:
            mean = plus(mean, scale(w, F(1, len(paths))))
            for _, _, _, _, edge in edges:
                congestion[edge] = congestion.get(edge, F(0)) + F(len(edges), len(paths))
        mean24 = ZERO
        for order in ORDERS:
            mean24 = plus(mean24, scale(path(x, order)[0], F(1, 24)))
        assert mean == mean24
        means[x] = mean
    assert unique_paths == 633
    assert max(congestion.values()) == 27
    assert means[ROOT] == I
    gram, jensen = ZERO, ZERO
    for x in POINTS:
        gram = plus(gram, scale(multiply(means[x], transpose(means[x])), F(1, 81)))
        for order in ORDERS:
            difference = minus(path(x, order)[0], means[x])
            jensen = plus(jensen, scale(multiply(difference, transpose(difference)),
                                       F(1, 24*81)))
    assert minus(I, gram) == jensen
    lower_minors = principal_minors(minus(gram, scale(I, F(1, 81))))
    upper_minors = principal_minors(minus(I, gram))
    assert all(v >= 0 for v in lower_minors + upper_minors)
    assert gram != I
    return all_paths, means, congestion, {
        "fine_sites": 81, "full_fine_majorana_coordinates": 972,
        "coarse_majorana_coordinates": 12, "coordinate_orders": 24,
        "unique_shortest_paths_per_cell": unique_paths,
        "maximum_exact_edge_congestion": "27",
        "all_shortest_and_24_order_averages_identical": True,
        "root_coefficient": "1/9",
        "gram_lower_bound": "1/81", "gram_upper_bound": "1",
        "jensen_identity_exact": True, "raw_block_is_not_coisometric": True,
        "gram": [[str(v) for v in row] for row in gram],
        "principal_minors_checked": len(lower_minors) + len(upper_minors),
    }


def check_variance(paths, means, congestion):
    records = []
    for sample in range(3):
        psi = {
            x: tuple(tuple(F(((k+1)*(c+2)+(sample+2)*(s+1)) % 17-8, 7+sample)
                           for s in range(4)) for c in range(3))
            for k, x in enumerate(POINTS)
        }
        q = tuple(tuple(F(0) for _ in range(4)) for _ in range(3))
        for x in POINTS:
            q = vplus(q, vscale(apply(means[x], psi[x]), F(1, 9)))
        average = vscale(q, F(1, 9))
        lhs = sum(norm2(v) for v in psi.values())
        variance, root_error, path_bound = F(0), F(0), F(0)
        for x, entries in paths.items():
            for w, edges in entries:
                value = apply(w, psi[x])
                weight = F(1, len(entries))
                variance += weight*norm2(vminus(value, average))
                root_error += weight*norm2(vminus(value, psi[ROOT]))
                telescoped = tuple(tuple(F(0) for _ in range(4)) for _ in range(3))
                edge_sum = F(0)
                for start, end, prefix, edge_w, _ in edges:
                    difference = vminus(apply(edge_w, psi[end]), psi[start])
                    telescoped = vplus(telescoped, apply(prefix, difference))
                    edge_sum += norm2(difference)
                assert telescoped == vminus(value, psi[ROOT])
                assert norm2(telescoped) <= len(edges)*edge_sum
                path_bound += weight*len(edges)*edge_sum
        assert lhs == norm2(q) + variance
        assert variance <= root_error <= path_bound
        edge_energy = F(0)
        weighted_energy = F(0)
        for (x, axis), coefficient in congestion.items():
            difference = vminus(apply(positive_link(x, axis), psi[shift(x, axis, 1)]), psi[x])
            edge_energy += norm2(difference)
            weighted_energy += coefficient*norm2(difference)
        assert path_bound == weighted_energy
        assert weighted_energy <= 27*edge_energy
        assert lhs <= norm2(q) + 27*edge_energy
        records.append({"sample": sample, "fine_norm_squared": str(lhs),
                        "blocked_norm_squared": str(norm2(q)),
                        "weighted_variance": str(variance),
                        "root_error": str(root_error),
                        "path_energy": str(path_bound),
                        "internal_edge_energy": str(edge_energy)})
    return {"full_spin_color_test_vectors": len(records),
            "every_path_telescoping_identity_exact": True,
            "variance_identity_exact": True, "poincare_inequalities": records}


def mass_after(m, count):
    return 2*3**count*m / (2+(3**count-1)*m)


def check_calendar():
    m = F(-1, 121)
    orbit = [m]
    for _ in range(4):
        m = 3*m/(1+m)
        orbit.append(m)
    assert orbit == [F(-1,121), F(-1,40), F(-1,13), F(-1,4), F(-1)]
    assert F(1,54) + orbit[0] == F(67,6534) > F(1,108)
    assert 1+orbit[-1] == 0
    radius = F(1,108)
    windows = []
    for count in range(1,9):
        lower = -2*radius / ((2+radius)*3**count-radius)
        upper = 2*radius / ((2-radius)*3**count+radius)
        assert mass_after(lower, count) == -radius
        assert mass_after(upper, count) == radius
        for seed in (lower, F(0), upper, (lower+upper)/2):
            actual = seed
            for level in range(count+1):
                assert actual == mass_after(seed,level)
                assert -radius <= actual <= radius
                if level < count:
                    actual = 3*actual/(1+actual)
        pole = F(-2,3**count-1)
        assert mass_after(pole,count-1) == -1
        windows.append({"substeps":count,"radius":str(radius),
                        "bare_lower":str(lower),"bare_upper":str(upper),
                        "zero_fluctuation_boundary":str(pole)})
    # The exact SU(2) seam holonomy is i sigma_3; its Ad matrix is real.
    adjoint = ((F(-1),F(0),F(0)),(F(0),F(-1),F(0)),(F(0),F(0),F(1)))
    assert determinant(adjoint) == 1
    thermal = scale(adjoint,-1)
    assert thermal[0][0] == thermal[1][1] == 1
    assert thermal[2][2] == -1
    tested_links = 0
    period = 4*3**5
    for _ in range(6):
        transports = [I]*(period-1)+[thermal]
        for transport in transports:
            assert transport[0] == (F(1),F(0),F(0))
            assert transport[1] == (F(0),F(1),F(0))
        tested_links += period
        if period > 4:
            coarse = [multiply(multiply(transports[3*x], transports[3*x+1]),
                               transports[3*x+2]) for x in range(period//3)]
            assert coarse == [I]*(period//3-1)+[thermal]
            period //= 3
    return {"physical_constant_mode_orbit":[str(v) for v in orbit],
            "bare_accretivity_margin":"67/6534",
            "fifth_fluctuation_constant_mode":"0",
            "thermal_seam_adjoint":[[str(v) for v in row] for row in thermal],
            "full_spin_color_constant_modes":8,
            "temporal_transports_checked":tested_links,
            "scope":"If preceding full Schur inverses exist, fifth has zero mode; earlier failure also disproves fixed-window all-step admission.",
            "backward_windows":windows}


def check_bounds():
    gamma, b = F(1,108), F(1)
    epsilon = gamma/(2*(8+255*b))
    assert epsilon == F(1,56808)
    delta = 8*epsilon+b*((1+epsilon)**8-1)
    assert 0 < delta < gamma/2
    exp_alpha = 1+gamma/16
    assert exp_alpha == F(1729,1728)
    assert 8*(exp_alpha-1) == gamma/2
    assert F(2)/gamma == 216
    assert 8+b+F(1,108) < 10
    return {"bare_gap":str(gamma),"inverse_norm":"108",
            "inverse_decay_prefactor":"216","exponential_of_decay_rate":str(exp_alpha),
            "fixed_mass_complex_link_radius":str(epsilon),
            "exact_complex_perturbation_at_radius":str(delta),
            "allowed_complex_perturbation":str(gamma/2),
            "operator_norm_upper_bound":str(8+b+F(1,108))}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    paths, means, congestion, gram = check_paths_and_gram()
    result = {
        "schema":1,"task":"W2 October route, Issue116",
        "author":"ChatGPT, GPT-6 Astra Pro, uniform_block agent",
        "input_pr124":"17afe8b9a789252b287ff4faab11af546ad16052",
        "canonical_input":"82be13a88f2fc0b8f30fa39f2201da0fc538b63f",
        "polar_input":"0d6283ea26755b4393ee75194c68b03fc33a6427",
        "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "arithmetic":"Python Fraction, exact rational throughout",
        "paths_and_gram":gram,"weighted_variance":check_variance(paths,means,congestion),
        "calendar":check_calendar(),"explicit_constants":check_bounds(),
        "status":"PASS",
        "scope":"Finite algebra only; uniform analytic estimates are proved in the separate note. No actual interacting calendar or next-input closure."
    }
    encoded = json.dumps(result,indent=2,sort_keys=True)+"\n"
    if args.output:
        args.output.write_text(encoded)
    print(json.dumps({"status":"PASS","paths":633,"edge_congestion":"27",
                      "fine_coordinates":972,"exact_backward_windows":8,
                      "fifth_fluctuation_mode":"0"},sort_keys=True))


if __name__ == "__main__":
    main()
