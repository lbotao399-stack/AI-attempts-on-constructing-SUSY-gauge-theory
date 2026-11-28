#!/usr/bin/env python3
"""Complete exact 64-state sign controls; no Wilson integral is evaluated."""

from fractions import Fraction
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json


HERE = Path(__file__).resolve().parent


def exact(value):
    return str(Fraction(value))


def metadata(path):
    raw = path.read_bytes()
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def canonical_action(mode, state, creation=False):
    occupied = bool(state & (1 << mode))
    if occupied == creation:
        return None
    return (state ^ (1 << mode), (-1) ** ((state & ((1 << mode) - 1)).bit_count()))


def compose_action(first, second, state):
    right = canonical_action(*second[:1], state, second[1])
    if right is None:
        return None
    left = canonical_action(*first[:1], right[0], first[1])
    return None if left is None else (left[0], left[1] * right[1])


def run():
    sources = json.loads((HERE / "source_registry.json").read_text())
    for source in sources["sources"]:
        assert metadata(HERE / source["local_path"]) == {
            key: source[key] for key in ("bytes", "sha256", "git_blob")
        }, source["path"]

    specification = importlib.util.spec_from_file_location(
        "pinned_complete_thermal_trace", HERE / "sources/verify_full_electric_wronskian_control.py")
    source = importlib.util.module_from_spec(specification)
    specification.loader.exec_module(source)

    # These identities visit every one of the 64 states and all 36 mode pairs.
    for first in range(6):
        for second in range(6):
            for state in range(64):
                for second_creation in (False, True):
                    result = {}
                    for ordered in (((first, False), (second, second_creation)),
                                    ((second, second_creation), (first, False))):
                        value = compose_action(*ordered, state)
                        if value is not None:
                            result[value[0]] = result.get(value[0], 0) + value[1]
                    result = {key: value for key, value in result.items() if value}
                    assert result == ({state: 1} if second_creation and first == second else {})

    annihilation = []
    for mode in range(6):
        matrix = [[0] * 64 for _ in range(64)]
        for state in range(64):
            value = canonical_action(mode, state)
            if value is not None:
                matrix[value[0]][state] = value[1]
        annihilation.append(matrix)
    eigenvalues = [Fraction(1, 2) ** ((state & 15).bit_count())
                   * Fraction(1, 3) ** ((state >> 4).bit_count()) for state in range(64)]

    def raw(weights):
        rows = [[[sum(weights[color] * annihilation[2 * color + spin][i][j]
                      for color in range(3)) for j in range(64)] for i in range(64)]
                for spin in range(2)]
        return source.coherent_rows(*rows)

    full = source.marked(raw([1, 1, 1]), eigenvalues)
    assert source.adjoint_check(full)
    assert all(any(full[a][i][j] and annihilation[mode][i][j]
                   for a in range(4) for i in range(64) for j in range(64))
               for mode in range(6))
    cap = Fraction(1, 2592)
    receipts = []
    for sign in (-1, 1):
        weights = [Fraction(1, 2) + sign * Fraction(1, 3888),
                   Fraction(1, 2) + sign * Fraction(1, 3888),
                   Fraction(1, 2) + sign * Fraction(1, 6912)]
        assert all(0 < weight < 1 for weight in weights)
        electric = source.marked(raw(weights), eigenvalues)
        magnetic = source.combine(full, electric, Fraction(-1))
        assert source.adjoint_check(electric) and source.adjoint_check(magnetic)
        assert all(any(electric[a][i][j] and magnetic[a][i][j]
                       for a in range(4) for j in range(64)) for i in range(64))
        for cutoff in (36, 39):
            time = cutoff // 3
            data = source.pair_data(eigenvalues, full, electric, cutoff, time,
                                    "sign=" + str(sign) + ", N=" + str(cutoff))
            partition, thermal, _ = source.trace_tools(eigenvalues, cutoff)
            half, third = Fraction(1, 2), Fraction(1, 3)
            partition_two, partition_three = 1 + half**cutoff, 1 + third**cutoff
            exact_current_one = (4 * (half**(cutoff-time) - half**time) / partition_two
                                 + 2 * (third**(cutoff-time) - third**time) / partition_three) / cutoff**3
            first_norm = 4 * (half**time + half**(cutoff-time)) / (cutoff**3 * partition_two)
            second_norm = 2 * (third**time + third**(cutoff-time)) / (cutoff**3 * partition_three)
            wronskian = Fraction(28, 3) * (half**(cutoff-time) * third**time
                                           - third**(cutoff-time) * half**time) / (
                                               cutoff**6 * partition_two * partition_three)
            assert partition == partition_two**4 * partition_three**2
            assert data["c1"] == exact_current_one
            assert data["c2"] == first_norm + second_norm
            assert data["wronskian"] == wronskian > 0
            assert data["determinant"] == wronskian / 2 > 0
            assert data["ward_numerator"] == sign * cap * wronskian / 2
            mixing = (data["s1"] * data["c2"] - data["s2"] * data["c1"]) / data["determinant"]
            mass = data["ward_numerator"] / data["determinant"]
            assert mixing == 0 and mass == sign * cap
            assert data["tau1"] < 0 < data["tau2"]

            electric_norm = thermal(source.coefficients(electric, electric), time)
            magnetic_norm = thermal(source.coefficients(magnetic, magnetic), time)
            mutual = thermal(source.coefficients(electric, magnetic), time)
            assert electric_norm > 0 and magnetic_norm > 0 and mutual > 0
            gram_determinant = electric_norm * magnetic_norm - mutual**2
            assert gram_determinant == first_norm * second_norm * Fraction(7, 62208)**2 > 0

            defect_one = -data["s1"] - cap * data["c1"]
            defect_two = -data["s2"] - cap * data["c2"]
            assert defect_one == (sign - 1) * cap * data["c1"]
            assert defect_two == (sign - 1) * cap * data["c2"]
            assert data["c1"] * defect_two - data["c2"] * defect_one == 0

            # Omitting the reverse image would make c1=-c2 at both neighbors.
            forward = (4 * half**time / partition_two + 2 * third**time / partition_three) / cutoff**3
            forward_plus = (4 * half**(time+1) / partition_two
                            + 2 * third**(time+1) / partition_three) / cutoff**3
            forward_minus = (4 * half**(time-1) / partition_two
                             + 2 * third**(time-1) / partition_three) / cutoff**3
            forward_difference = (forward_plus - forward_minus) / 2
            assert (-forward) * (-forward_difference) - forward * forward_difference == 0 < wronskian

            receipts.append({
                "N": cutoff, "t": time, "sign": sign,
                "electric_color_weights": [exact(value) for value in weights],
                "magnetic_color_weights": [exact(1-value) for value in weights],
                "partition": exact(partition),
                "complete_normalized_readouts": {key: exact(data[key]) for key in
                    ("c1", "c2", "s1", "s2", "tau1", "tau2")},
                "wronskian": exact(wronskian),
                "delta": exact(data["determinant"]),
                "P_over_Z_squared": exact(data["ward_numerator"]),
                "original_raw_P": exact(partition**2 * data["ward_numerator"]),
                "original_raw_delta": exact(partition**2 * data["determinant"]),
                "mixing": exact(mixing), "mass": exact(mass),
                "complete_Gram": {"electric": exact(electric_norm),
                                  "magnetic": exact(magnetic_norm),
                                  "mutual": exact(mutual),
                                  "determinant": exact(gram_determinant)},
                "bare_mass_assigned_to_auxiliary_Ward_identity": exact(cap),
                "complete_auxiliary_defect_readouts": [exact(defect_one), exact(defect_two)],
                "transverse_defect": "0",
            })

    groups = [
        "all_six_canonical_modes_and_every_64_state_CAR",
        "all_four_Majorana_rows_all_colors_positive_E_and_B_weights",
        "complete_partition_and_both_thermal_readouts_at_N36_and_N39",
        "exact_Wronskian_determinant_and_signed_numerator_in_all_four_cases",
        "zero_mixing_and_opposite_original_cap_endpoint_masses",
        "strict_full_E_B_Gram_and_positive_mutual_pairing",
        "complete_auxiliary_signed_defect_and_zero_transverse_combination",
        "thermal_image_omission_is_detected",
    ]
    return {"schema_version": 1,
            "input_commit": "47c86c54fef029f2fd68d024d02c39a605bd7459",
            "author": "ChatGPT, GPT-6 Astra Pro, /root/tuning_sign",
            "status": "passed", "declared_grouped_exact_checks": len(groups),
            "checks": groups, "complete_cases": receipts,
            "inherited_trace_identity_assertions_inside_coverage": len(source.CHECKS),
            "source_pins_verified_separately": len(sources["sources"]),
            "full_Fock_states": 64, "complex_modes": 6, "spinor_rows": 4, "colors": 3,
            "physical_Wilson_integrals_evaluated": [],
            "actual_Wilson_endpoint_sign_proved": False, "actual_tuned_mass_proved": False,
            "new_score_credit": "0", "auxiliary_only": True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    result = run()
    destination = HERE / "full_thermal_numerator_sign_certificate.json"
    if options.write:
        destination.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    else:
        assert json.loads(destination.read_text(encoding="utf-8")) == result
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
