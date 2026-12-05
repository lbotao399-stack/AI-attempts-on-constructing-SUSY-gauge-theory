#!/usr/bin/env python3
"""Independent exact Clifford/orbit/Fierz certificate for overlap E01.

Human operator: Li Botao. Reviewer: GPT-6 Astra Pro /root/current_basis.
The four literal donor gamma matrices are those already used in
../../verify_overlap.py. No field/operator normalization is changed.
This is a finite exhaustive algebra certificate, not an analytic RG proof.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path

import sympy as s


def matrices():
    i = s.I
    gamma = [
        s.Matrix([[0, 0, 0, -i], [0, 0, -i, 0], [0, i, 0, 0], [i, 0, 0, 0]]),
        s.Matrix([[0, 0, 0, -1], [0, 0, 1, 0], [0, 1, 0, 0], [-1, 0, 0, 0]]),
        s.Matrix([[0, 0, -i, 0], [0, 0, 0, i], [i, 0, 0, 0], [0, -i, 0, 0]]),
        s.Matrix([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]]),
    ]
    chir = s.diag(1, 1, -1, -1)
    spin_j = s.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]])
    return gamma, chir, spin_j.inv() * chir


def orbit_list(elements, permutations, action):
    pending = set(elements)
    result = []
    while pending:
        first = min(pending)
        orbit = sorted({action(first, p) for p in permutations})
        result.append(orbit)
        pending.difference_update(orbit)
    return result


def main():
    gamma, chir, charge = matrices()
    identity = s.eye(4)
    checks = []

    def check(name, condition):
        assert bool(condition), name
        checks.append(name)

    check("literal_charge_skew", charge.T == -charge)
    check("literal_chir_product", gamma[0] * gamma[1] * gamma[2] * gamma[3] == chir)
    for mu, nu in itertools.product(range(4), repeat=2):
        check(f"Clifford_{mu+1}_{nu+1}", gamma[mu]*gamma[nu] + gamma[nu]*gamma[mu] == 2*(mu == nu)*identity)
    for mu in range(4):
        check(f"charge_{mu+1}", gamma[mu].T*charge == -charge*gamma[mu])
        lift = s.I*chir*gamma[mu]
        check(f"axis_reflection_C_{mu+1}", lift.T*charge*lift == charge)
        check(f"axis_reflection_det_{mu+1}", lift.det() == 1)
        check(f"axis_reflection_chir_{mu+1}", lift*chir*lift.inv() == -chir)
        for nu in range(4):
            check(f"axis_reflection_gamma_{mu+1}_{nu+1}", lift*gamma[nu]*lift.inv() == (-1 if mu == nu else 1)*gamma[nu])
    for mu, nu in itertools.combinations(range(3), 2):
        lift = s.I*chir*(gamma[mu]-gamma[nu])/s.sqrt(2)
        check(f"spatial_transposition_C_{mu+1}_{nu+1}", s.simplify(lift.T*charge*lift) == charge)
        check(f"spatial_transposition_det_{mu+1}_{nu+1}", s.simplify(lift.det()) == 1)
        for rho in range(4):
            target = nu if rho == mu else mu if rho == nu else rho
            check(f"spatial_transposition_gamma_{mu+1}_{nu+1}_{rho+1}", s.simplify(lift*gamma[rho]*lift.inv()) == gamma[target])

    for degree in range(5):
        for indices in itertools.combinations(range(4), degree):
            matrix = identity
            for mu in indices:
                matrix *= gamma[mu]
            sign = (-1)**(degree*(degree+1)//2)
            check("transpose_" + str(indices), matrix.T*charge == sign*charge*matrix)

    quarter_turn = s.I*chir
    check("onsite_mass_spurion_sign", quarter_turn.T*charge*quarter_turn == -charge)
    check("onsite_half_turn_source_parity", quarter_turn**2 == -identity)
    for mu in range(4):
        check(f"vector_bilinear_axial_{mu+1}", quarter_turn.T*charge*gamma[mu]*quarter_turn == charge*gamma[mu])
        check(f"outside_vector_axial_{mu+1}", gamma[mu]*quarter_turn == -quarter_turn*gamma[mu])
    for mu, nu in itertools.combinations(range(4), 2):
        plane = gamma[mu]*gamma[nu]
        check(f"two_form_bilinear_axial_{mu+1}_{nu+1}", quarter_turn.T*charge*plane*quarter_turn == -charge*plane)
        check(f"relevant_plane_axial_{mu+1}_{nu+1}", plane*quarter_turn == quarter_turn*plane)
    # Synthetic exact full-spin GW algebra witnesses, including a singular
    # four-mode example. They check the source identities, not lattice topology.
    for name, overlap in [
        ("singular_four_spin", s.diag(0, 0, 1, 1)),
        ("rational_eight_spin", s.Rational(9, 25)*s.eye(8)+s.Rational(12, 25)*s.kronecker_product(gamma[3], s.Matrix([[0, 1], [-1, 0]]))),
    ]:
        copies = overlap.rows//4
        c = s.kronecker_product(charge, s.eye(copies))
        q = s.kronecker_product(chir, s.eye(copies))
        one = s.eye(overlap.rows)
        zero = s.zeros(overlap.rows)
        check(name+"_GW", overlap*q+q*overlap == 2*overlap*q*overlap)
        lift = s.BlockMatrix([[q*(one-overlap), q], [q*overlap, zero]]).as_explicit()
        quadratic = s.diag(c*overlap, -c)
        projection = s.Matrix.hstack(one, one)
        check(name+"_doubled_congruence", lift.T*quadratic+quadratic*lift == s.zeros(2*overlap.rows))
        check(name+"_onsite_sum", projection*lift == q*projection)
        check(name+"_trace_anomaly", s.trace(lift) == s.trace(q*(one-overlap)))
        mass = s.Symbol("mass", real=True)
        full_massive = s.BlockMatrix([[c*overlap+mass*c, mass*c], [mass*c, (mass-1)*c]]).as_explicit()
        n = overlap.rows
        top = full_massive[:n, :n]
        cross = full_massive[:n, n:]
        lower = full_massive[n:, n:]
        schur = top-cross*lower.inv()*full_massive[n:, :n]
        check(name+"_mass_Schur", s.simplify(schur-c*(mass*one+(1-mass)*overlap)/(1-mass)) == zero)

    pairs = list(itertools.combinations(range(4), 2))
    triples = list(itertools.combinations_with_replacement(range(4), 3))

    def cubic_column(matrix):
        return s.Matrix([
            (charge*matrix)[a, b]*matrix[out, c]
            + (charge*matrix)[a, c]*matrix[out, b]
            + (charge*matrix)[b, c]*matrix[out, a]
            for out in range(4) for a, b, c in triples
        ])

    vectors = [cubic_column(matrix) for matrix in gamma]
    two_forms = {(a, b): cubic_column(gamma[a]*gamma[b]) for a, b in pairs}
    cubic = s.Matrix.hstack(*vectors, *[two_forms[p] for p in pairs])
    check("full_cubic_shape", cubic.shape == (80, 10))
    check("vector_Fierz", sum(vectors, s.zeros(80, 1)) == s.zeros(80, 1))
    for mu in range(4):
        check(f"two_form_Fierz_{mu+1}", sum((two_forms[tuple(sorted((mu, nu)))] for nu in range(4) if mu != nu), s.zeros(80, 1)) == vectors[mu])
    basis_columns = [0, 1, 2, 4, 5]
    witness_rows = [1, 8, 10, 13, 15]
    witness = cubic.extract(witness_rows, basis_columns)
    check("full_cubic_rank", cubic.rank() == 5)
    check("full_cubic_explicit_minor", witness.det() == 48)
    for column_index in range(cubic.cols):
        check(f"complete_cubic_axial_tensor_{column_index}", all(
            s.simplify((s.prod(quarter_turn[j, j] for j in triple)+quarter_turn[out, out])*cubic[row_index, column_index]) == 0
            for row_index, (out, triple) in enumerate(itertools.product(range(4), triples))))

    repeated = [("r", mu, nu) for mu in range(4) for nu in range(4) if mu != nu]
    distinct = [("d", rho, mu, nu) for mu, nu in pairs for rho in range(4) if rho not in (mu, nu)]
    derivative = repeated + distinct
    cubic_labels = [("v", mu) for mu in range(4)] + [("t", mu, nu) for mu, nu in pairs]
    coordinates = [(side, *d) for side in ("A", "B") for d in derivative] + [("O", *c) for c in cubic_labels]
    position = {label: i for i, label in enumerate(coordinates)}

    def relation(entries):
        row = [s.Integer(0)]*len(coordinates)
        for label, coefficient in entries.items():
            row[position[label]] = coefficient
        return row

    relations = [relation({("A", *d): 1, ("B", *d): 1}) for d in derivative]
    for triple in itertools.combinations(range(4), 3):
        relations.append(relation({("A", "d", rho, *tuple(i for i in triple if i != rho)): 1 for rho in triple}))
    for mu, nu in pairs:
        entries = {("B", "r", mu, nu): -1, ("B", "r", nu, mu): -1}
        entries.update({("B", "d", rho, mu, nu): 1 for rho in range(4) if rho not in (mu, nu)})
        relations.append(relation(entries))
        check(f"gluino_Clifford_{mu+1}_{nu+1}", all(
            gamma[mu]*gamma[nu]*gamma[rho] ==
            (-gamma[nu] if rho == mu else gamma[mu] if rho == nu else gamma[rho]*gamma[mu]*gamma[nu])
            for rho in range(4)))
    # This variable is ONLY the symbolic relation-matrix coefficient. In the
    # proof its value is 1/[8(beta/4 + integral((X_1 f)^2)/w(1))] > 0.
    # No coupling or field in the physical measure is set to one.
    gauge_coefficient = s.Symbol("actual_positive_gauge_EOM_coefficient", positive=True)
    for nu in range(4):
        entries = {("A", "r", mu, nu): 1 for mu in range(4) if mu != nu}
        entries[("O", "v", nu)] = gauge_coefficient
        relations.append(relation(entries))
    for null in cubic.nullspace():
        relations.append(relation({("O", *label): null[i] for i, label in enumerate(cubic_labels)}))

    def action(label, permutation):
        if label[1] in ("r", "v"):
            return (label[0], label[1], *(permutation[i] for i in label[2:]))
        if label[1] == "d":
            return (label[0], "d", permutation[label[2]], *sorted(permutation[i] for i in label[3:]))
        return (label[0], "t", *sorted(permutation[i] for i in label[2:]))

    groups = []
    for lengths, expected in [((1, 1, 1), (96, 2, 6, 1, 2)), ((1, 1, 2), (32, 4, 14, 3, 8)), ((1, 2, 3), (16, 6, 24, 5, 16))]:
        permutations = [tuple(p)+(3,) for p in itertools.permutations(range(3)) if all(lengths[i] == lengths[p[i]] for i in range(3))]
        pair_orbits = orbit_list(pairs, permutations, lambda pair, p: tuple(sorted(p[i] for i in pair)))
        derivative_orbits = orbit_list(derivative, permutations, lambda d, p: action(("A", *d), p)[1:])
        cubic_orbits = orbit_list(cubic_labels, permutations, lambda d, p: action(("O", *d), p)[1:])
        raw_columns = {("v", mu): vectors[mu] for mu in range(4)}
        raw_columns.update({("t", *pair): two_forms[pair] for pair in pairs})
        grouped_cubic = s.Matrix.hstack(*[sum((raw_columns[label] for label in orbit), s.zeros(80, 1)) for orbit in cubic_orbits])

        order = 0
        char_two = char_derivative = 0
        for permutation in permutations:
            for signs in itertools.product((-1, 1), repeat=4):
                rotation = s.zeros(4)
                for old, new in enumerate(permutation):
                    rotation[new, old] = signs[old]
                order += 1
                two_form_character = (s.trace(rotation)**2 - s.trace(rotation**2))/2
                clifford_character = (identity+rotation).det()
                char_two += clifford_character*two_form_character
                char_derivative += clifford_character*two_form_character*s.trace(rotation)
        check(f"group_{lengths}_order", order == expected[0])
        check(f"group_{lengths}_two_form_character", char_two/order == expected[1] == len(pair_orbits))
        check(f"group_{lengths}_derivative_character", char_derivative/order == expected[2] == len(derivative_orbits))
        check(f"group_{lengths}_cubic_rank", grouped_cubic.rank() == expected[3])

        all_orbits = orbit_list(coordinates, permutations, action)
        projected_relations = []
        for row in relations:
            averaged = [s.Integer(0)]*len(coordinates)
            for permutation in permutations:
                for label, coefficient in zip(coordinates, row):
                    averaged[position[action(label, permutation)]] += coefficient
            check(f"group_{lengths}_relation_orbit_{len(projected_relations)}", all(len({averaged[position[label]] for label in orbit}) == 1 for orbit in all_orbits))
            projected_relations.append([averaged[position[orbit[0]]] for orbit in all_orbits])
        relation_rank = s.Matrix(projected_relations).rank()
        quotient = len(all_orbits)-relation_rank
        check(f"group_{lengths}_quotient", quotient == expected[4])
        groups.append({
            "spatial_length_equality_pattern": list(lengths),
            "coordinate_group_order": order,
            "F_lambda_multiplicity": len(pair_orbits),
            "derivative_channels_per_position": len(derivative_orbits),
            "derivative_channels_both_positions": 2*len(derivative_orbits),
            "raw_cubic_orbit_count": len(cubic_orbits),
            "cubic_rank_after_Fierz": grouped_cubic.rank(),
            "mass_descendant_count": len(pair_orbits),
            "raw_quotient_columns_including_Fierz": len(all_orbits),
            "relation_rank_including_Fierz": relation_rank,
            "massless_continuum_jet_quotient_dimension": quotient,
            "pair_orbits_one_based": [[list(i+1 for i in pair) for pair in orbit] for orbit in pair_orbits],
            "derivative_orbits_one_based": [[[label[0], *[i+1 for i in label[1:]]] for label in orbit] for orbit in derivative_orbits],
            "cubic_orbits_one_based": [[[label[0], *[i+1 for i in label[1:]]] for label in orbit] for orbit in cubic_orbits],
        })
    here = Path(__file__).resolve().parent
    result = {
        "task": "Issue305 / adjoint_overlap / E01",
        "starting_main": "6035fea1e48b7fbf4cd5d66beff61fda9101ecba",
        "reviewed_main": "16b339afb085c1c1a8dfa6ca6f02ec49f55d221f",
        "reviewer": "ChatGPT GPT-6 Astra Pro /root/current_basis",
        "human_operator": "Li Botao",
        "scope": "Exact finite Clifford, coordinate-character, orbit, Fierz and formal continuum-jet quotient certificate; no source estimate or anomaly cancellation.",
        "checks": len(checks),
        "all_passed": True,
        "literal_gamma_donor": "yang-mills-group/OpenAI-chiral-20261115@986dd35e0c0c930b90b0cd5886fb066ff7126be0:YM/CF/Lattice/Cliff.lean",
        "full_cubic_tensor_shape": list(cubic.shape),
        "full_cubic_tensor_rank": 5,
        "explicit_rank_five_minor": [[str(x) for x in row] for row in witness.tolist()],
        "explicit_rank_five_minor_determinant": str(witness.det()),
        "groups": groups,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_hashes": {name: hashlib.sha256((here.parent.parent/name).read_bytes()).hexdigest() for name in ["e01_symmetry_audit.md", "e01_rectangular_check.py", "e01_rectangular_review.md", "onsite_axial_sources.md", "ward20_current_and_defect.md", "gauge_weight.md", "verify_overlap.py"]},
        "actual_EOM_addendum_sha256": hashlib.sha256((here/"actual_overlap_EOM_jet_addendum.md").read_bytes()).hexdigest() if (here/"actual_overlap_EOM_jet_addendum.md").exists() else None,
        "check_names": checks,
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
