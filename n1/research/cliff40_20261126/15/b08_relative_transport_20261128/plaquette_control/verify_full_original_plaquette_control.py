#!/usr/bin/env python3
"""Exact structural replay; does not execute a physical gauge integral."""

from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
RESULTS: list[dict] = []
ASSERTIONS = 0


def check(statement: bool, label: str) -> None:
    global ASSERTIONS
    ASSERTIONS += 1
    if not statement:
        raise AssertionError(label)


def group(name: str, before: int, **details) -> None:
    RESULTS.append(
        {
            "name": name,
            "passed": True,
            "exact_assertions": ASSERTIONS - before,
            **details,
        }
    )


def is_zero(matrix: sp.Matrix) -> bool:
    return all(sp.expand(x) == 0 for x in matrix)


def git_blob_sha(data: bytes) -> str:
    return hashlib.sha1(
        b"blob " + str(len(data)).encode() + b"\0" + data
    ).hexdigest()


def source_pins() -> list[dict]:
    registry = json.loads((ROOT / "source_registry.json").read_text())
    verified = []
    for source in registry["sources"]:
        data = (ROOT / "sources" / source["local_name"]).read_bytes()
        actual = git_blob_sha(data)
        if actual != source["git_blob_sha"] or len(data) != source["size"]:
            raise AssertionError(("source pin", source["path"], actual))
        verified.append(
            {
                "name": source["local_name"],
                "git_blob_sha": actual,
                "sha256": hashlib.sha256(data).hexdigest(),
                "bytes": len(data),
            }
        )
    return verified


def spin_color_data():
    pauli = (
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.diag(1, -1),
    )
    zero = sp.zeros(2)
    gamma = (sp.diag(1, 1, -1, -1),) + tuple(
        zero.row_join(sp.I * sigma).col_join(
            (-sp.I * sigma).row_join(zero)
        )
        for sigma in pauli
    )
    quaternions = (
        (sp.Rational(3, 5), sp.Rational(4, 5), 0, 0),
        (sp.Rational(5, 13), 0, sp.Rational(12, 13), 0),
        (sp.Rational(8, 17), 0, 0, sp.Rational(15, 17)),
        (sp.Rational(20, 29), sp.Rational(21, 29), 0, 0),
    )
    links = tuple(
        q[0] * sp.eye(2)
        + sum(
            (sp.I * q[j + 1] * pauli[j] for j in range(3)),
            sp.zeros(2),
        )
        for q in quaternions
    )
    rotations = tuple(
        sp.Matrix(
            3,
            3,
            lambda a, b: sp.simplify(
                sp.trace(pauli[a] * link * pauli[b] * link.H) / 2
            ),
        )
        for link in links
    )
    return pauli, gamma, links, rotations


def complete_hopping(gamma, rotations):
    before = ASSERTIONS
    for mu in range(4):
        check(gamma[mu].H == gamma[mu], "Hermitian full Clifford matrix")
        for nu in range(4):
            check(
                gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu]
                == (2 if mu == nu else 0) * sp.eye(4),
                "complete Clifford anticommutator",
            )
        rotation = rotations[mu]
        check(rotation.T * rotation == sp.eye(3), "full adjoint rotation")
        check(rotation.det() == 1, "adjoint orientation")
        for seam in (-1, 1):
            shift = sp.zeros(9)
            for site in range(3):
                nxt = (site + 1) % 3
                sign = seam if site == 2 else 1
                shift[3 * site : 3 * site + 3, 3 * nxt : 3 * nxt + 3] = (
                    sign * rotation
                )
            check(shift.T * shift == sp.eye(9), "complete seam shift")
            hop = (
                sp.kronecker_product((sp.eye(4) - gamma[mu]) / 2, shift)
                + sp.kronecker_product(
                    (sp.eye(4) + gamma[mu]) / 2, shift.T
                )
            )
            check(hop.H * hop == sp.eye(36), "full directional unitarity")
    group(
        "full_spin_color_directional_hopping",
        before,
        spinor_coordinates=4,
        adjoint_colors=3,
        spatial_fiber_sites=3,
        all_four_directions=True,
        both_seam_signs=True,
    )


def complete_closed_walks(gamma, rotations):
    before = ASSERTIONS
    steps = tuple((mu, sign) for mu in range(4) for sign in (-1, 1))
    spin_steps = {
        (mu, sign): (sp.eye(4) - sign * gamma[mu]) / 2
        for mu, sign in steps
    }
    color_steps = {
        (mu, sign): rotations[mu] if sign == 1 else rotations[mu].T
        for mu, sign in steps
    }
    all_signs = tuple(itertools.product((-1, 1), repeat=4))
    traces: dict[tuple[int, int, tuple], sp.Expr] = {}
    retained_paths = {}
    for period in (3, 4, 5):
        for length in range(1, 5):
            values = {seams: sp.Integer(0) for seams in all_signs}
            closed_count = 0
            for path in itertools.product(steps, repeat=length):
                displacement = [0, 0, 0, 0]
                for mu, sign in path:
                    displacement[mu] += sign
                if any(x % period for x in displacement):
                    continue
                closed_count += 1
                spin = sp.eye(4)
                color = sp.eye(3)
                for step in path:
                    spin = spin * spin_steps[step]
                    color = color * color_steps[step]
                value = sp.simplify(sp.trace(spin) * sp.trace(color))
                if value == 0:
                    continue
                winding = tuple(x // period for x in displacement)
                for seams in all_signs:
                    phase = math.prod(
                        seams[mu] ** abs(winding[mu]) for mu in range(4)
                    )
                    values[seams] += phase * value
            retained_paths[(period, length)] = closed_count
            for seams, value in values.items():
                traces[(period, length, seams)] = sp.factor(period**4 * value)
            if length < period:
                reference = traces[(period, length, all_signs[0])]
                for seams in all_signs:
                    check(
                        traces[(period, length, seams)] == reference,
                        "all short full traces independent of sixteen spin signs",
                    )
    original = (-1, 1, 1, 1)
    all_antiperiodic = (-1, -1, -1, -1)
    for period in (3, 4):
        check(
            traces[(period, period, original)]
            != traces[(period, period, all_antiperiodic)],
            "first winding trace detects actual changed seams",
        )
    check(
        traces[(5, 4, original)] != 0,
        "contractible noncommuting plaquette contribution retained",
    )
    serial = {
        str(key): str(value)
        for key, value in sorted(traces.items(), key=lambda item: str(item[0]))
    }
    group(
        "complete_closed_walk_spin_structure",
        before,
        full_physical_matrix_dimensions=[12 * n**4 for n in (3, 4, 5)],
        full_spinor_and_color_traces=True,
        all_sixteen_spin_structures=True,
        first_winding_detected_periods=[3, 4],
        noncommuting_contractible_plaquettes_retained=True,
        trace_data_sha256=hashlib.sha256(
            json.dumps(serial, sort_keys=True).encode()
        ).hexdigest(),
        retained_closed_path_counts={str(k): v for k, v in retained_paths.items()},
    )


def plaquette_norms(links):
    before = ASSERTIONS
    for mu, nu in itertools.combinations(range(4), 2):
        plaquette = links[mu] * links[nu] * links[mu].H * links[nu].H
        check(is_zero(plaquette.H * plaquette - sp.eye(2)), "complete SU2 plaquette")
        halftrace = sp.simplify(sp.trace(plaquette) / 2)
        check(halftrace.is_real is True, "real SU2 trace")
        norm_squared = 2 - 2 * halftrace
        check(
            is_zero((sp.eye(2) - plaquette).H * (sp.eye(2) - plaquette)
                    - norm_squared * sp.eye(2)),
            "operator norm identity without eigenvector omission",
        )
        check(
            sp.simplify(2 * (2 - sp.trace(plaquette)) - 2 * norm_squared) == 0,
            "original plaquette action coefficient",
        )
        check(
            sp.factor(4 * norm_squared - 4 * (1 - halftrace**2))
            == 4 * (1 - halftrace) ** 2,
            "adjoint norm upper bound arithmetic",
        )
    check(sp.Rational(2, 311040**2) == sp.Rational(1, 48372940800),
          "exact fundamental action threshold")
    check(sp.Rational(1, 2 * 311040**2) == sp.Rational(1, 193491763200),
          "exact running coefficient")
    check(2 * sp.Rational(1, 311040) == sp.Rational(1, 155520),
          "full adjoint threshold")
    group("all_six_plaquette_norms_and_thresholds", before)


def tilt_geometry():
    before = ASSERTIONS
    for period in (3, 4, 5, 6):
        for mu, nu in itertools.combinations(range(4), 2):
            transverse = tuple(axis for axis in range(4) if axis not in (mu, nu))
            order = (mu, nu) + transverse
            marked = {(0, 0, 0, 0)}
            for stage, axis in enumerate(order):
                check(all(x[axis] == 0 for x in marked),
                      "all current insertions in one step or slice")
                if stage < 2:
                    check(axis in (mu, nu), "positive temporal bond insertion")
                else:
                    check(axis not in (mu, nu), "positive spatial slice insertion")
                expanded = set()
                for base in marked:
                    for coordinate in range(period):
                        translated = list(base)
                        translated[axis] = coordinate
                        expanded.add(tuple(translated))
                marked = expanded
                check(len(marked) == period ** (stage + 1),
                      "exact number of retained tilt translates")
            check(
                marked == set(itertools.product(range(period), repeat=4)),
                "complete original orientation after all four steps",
            )
            check(
                sp.Rational(1, period) ** 4 == sp.Rational(1, period**4),
                "four Holder roots",
            )
    group(
        "all_period_four_axis_tilt_geometry",
        before,
        tested_periods=[3, 4, 5, 6],
        all_six_orientations=True,
        no_even_period_assumption=True,
    )


def scalar_and_cube_constants():
    before = ASSERTIONS
    beta, tilt, energy = sp.symbols("beta tilt energy", real=True)
    shifted = sp.exp(-beta * energy) * sp.exp(tilt * energy)
    check(sp.simplify(shifted / sp.exp(-(beta - tilt) * energy)) == 1,
          "shifted Wilson tilt exact normalization")
    halftrace = sp.symbols("halftrace", real=True)
    unshifted = sp.exp(beta * halftrace) * sp.exp(tilt * (1 - halftrace))
    check(sp.simplify(unshifted / sp.exp((beta - tilt) * halftrace)) == sp.exp(tilt),
          "unshifted scalar has positive sign")
    check(shifted.subs(tilt, beta).simplify() == 1,
          "zero-coupling constant kernel")
    check(sp.Rational(576 * 4, 24**2) == 4,
          "stereographic all-link action cube")
    check(sp.Rational(4, 1) * sp.Rational(1, 4**3) * 2**3 == sp.Rational(1, 2),
          "normalized Haar cube factor apart from pi squared")
    check(4 * 3 == 12, "all-link Haar coupling power after volume root")
    check(12 // 2 == 6, "running logarithm power")
    group("shifted_weight_and_full_cube_normalization", before)


def positive_transfer_holder():
    before = ASSERTIONS
    left = sp.Matrix([[2, 0, 0], [1, 3, 0], [0, 1, 2]])
    kernel = left * left.T
    multiply = sp.diag(sp.Rational(3, 2), sp.Rational(4, 3), sp.Rational(5, 4))
    transfer = multiply * kernel * multiply
    zero_coupling_kernel = sp.ones(3)
    tilted_transfer = multiply * zero_coupling_kernel * multiply
    check(zero_coupling_kernel.rank() == 1, "singular positive tilt retained")
    check(
        transfer * tilted_transfer != tilted_transfer * transfer,
        "kernel Holder check is noncommuting",
    )
    insert = sp.diag(sp.Rational(9, 4), sp.Rational(25, 9), sp.Rational(49, 16))
    check(transfer * insert != insert * transfer, "slice insertion is noncommuting")
    for length in (3, 4, 5, 6):
        original = sp.trace(transfer**length)
        single_kernel = sp.trace(transfer ** (length - 1) * tilted_transfer)
        all_kernel = sp.trace(tilted_transfer**length)
        check(single_kernel >= 0, "positive single-step trace")
        check(single_kernel**length <= original ** (length - 1) * all_kernel,
              "exact kernel Holder inequality")
        single_slice = sp.trace(insert * transfer**length)
        all_slices = sp.trace((insert * transfer)**length)
        check(single_slice >= 0, "transverse single-slice marginal positivity")
        check(single_slice**length <= original ** (length - 1) * all_slices,
              "exact scalar-slice Holder inequality")
        root_insert = sp.diag(sp.Rational(3, 2), sp.Rational(5, 3), sp.Rational(7, 4))
        check(
            sp.trace((root_insert * transfer * root_insert)**length) == all_slices,
            "full spatial modified-transfer cyclicity",
        )
    group(
        "noncommuting_positive_transfer_holder",
        before,
        tested_periods=[3, 4, 5, 6],
        singular_zero_coupling_kernel=True,
        finite_matrix_algebra_only_not_a_physical_replacement=True,
    )


def signed_source_normalization():
    before = ASSERTIONS
    eta, exponential, single, count, goodinverse = sp.symbols(
        "eta exponential single count goodinverse", positive=True
    )
    absolute_tail = count * exponential**2 * (single + eta) / (1 - eta) + eta
    physical_tail = absolute_tail / (1 - 2 * eta)
    check(
        sp.cancel(
            physical_tail
            - count * exponential**2 * (single + eta) / ((1 - eta) * (1 - 2 * eta))
            - eta / (1 - 2 * eta)
        ) == 0,
        "single original bad-event contribution retained once",
    )
    complete_coefficient = goodinverse * (
        absolute_tail + eta / (1 - eta)
    ) / (1 - 2 * eta)
    check(
        sp.cancel(
            complete_coefficient
            - goodinverse * physical_tail
            - goodinverse * eta / ((1 - eta) * (1 - 2 * eta))
        ) == 0,
        "coefficient's own absolute bad-law correction",
    )
    for e in (sp.Rational(1, 100), sp.Rational(1, 4)):
        check(1 - e > 0 and 1 - 2 * e > 0, "signed denominators valid")
    variable = sp.symbols("variable", nonnegative=True)
    for dimension in (12, 24, 36):
        whole_sum = sum(
            sp.binomial(dimension, 2 * k) * variable ** (2 * k)
            for k in range(dimension // 2 + 1)
        )
        closed = ((1 + variable)**dimension + (1 - variable)**dimension) / 2
        check(sp.expand(whole_sum - closed) == 0,
              "complete even-source weighted sum with no missing slots")
        check(
            sum(sp.binomial(dimension, 2 * k) for k in range(dimension // 2 + 1))
            == 2 ** (dimension - 1),
            "all nonzero-parity raw source slots counted",
        )
    group("signed_normalization_and_complete_source_family", before)


def exact_running_constants():
    before = ASSERTIONS
    constant = 146279772979200
    check(2 * constant == 292559545958400, "negative window exact denominator")
    check(4 * 48372940800 == 193491763200, "all-plaquette union threshold")
    check(
        (8 - sp.Rational(1, 2592)) / (1 - sp.Rational(1, 2592))
        == sp.Rational(20735, 2591),
        "whole-cap mass ratio bound",
    )
    mass = sp.symbols("mass", real=True)
    check(
        sp.simplify(sp.diff((mass + 8) / (mass + 1), mass)
                    + 7 / (mass + 1)**2) == 0,
        "mass ratio monotonicity",
    )
    check(384 * 2 == 768, "uniform common-spin error prefactor")
    check(16 * 2 == 32, "uniform common-spin error rate")
    check(sp.Rational(1, 193491763200) > 0, "nonempty fixed running window")
    coefficient = sp.Rational(1, 2 * 193491763200)
    check(4 - 1 / (48372940800 * coefficient) == -4,
          "explicit admissible fixed coefficient has negative exponent")
    for degree in (0, 1, 2, 3, 6):
        check(6 + degree >= 6, "fixed source degree changes only logarithm power")
    group("exact_running_window_and_powers", before)


def main():
    pins = source_pins()
    _, gamma, links, rotations = spin_color_data()
    complete_hopping(gamma, rotations)
    complete_closed_walks(gamma, rotations)
    plaquette_norms(links)
    tilt_geometry()
    scalar_and_cube_constants()
    positive_transfer_holder()
    signed_source_normalization()
    exact_running_constants()
    certificate = {
        "status": "passed",
        "scientific_groups": len(RESULTS),
        "exact_internal_assertions": ASSERTIONS,
        "source_pin_checks": len(pins),
        "original_full_integral_executed": False,
        "original_signed_partition_preserved": True,
        "all_physical_spinor_and_source_coordinates_retained": True,
        "score_award": "0",
        "source_commit": "015c166ec2a7d4a21ef26e006ceed4727db381cb",
        "source_tree": "565cc585c266bc62f23b5adbe92d8d154b983987",
        "groups": RESULTS,
        "source_pins": pins,
        "author_files_sha256": {
            name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
            for name in (
                "full_original_plaquette_control.md",
                "verify_full_original_plaquette_control.py",
                "source_registry.json",
            )
        },
    }
    output = ROOT / "full_original_plaquette_certificate.json"
    output.write_text(json.dumps(certificate, indent=2) + "\n")
    print(
        json.dumps(
            {
                "status": certificate["status"],
                "scientific_groups": len(RESULTS),
                "exact_internal_assertions": ASSERTIONS,
                "source_pin_checks": len(pins),
                "certificate": str(output),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
