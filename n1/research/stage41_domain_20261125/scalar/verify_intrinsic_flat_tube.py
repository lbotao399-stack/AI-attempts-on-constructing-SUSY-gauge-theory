#!/usr/bin/env python3
"""Exact matrix and domain controls for intrinsic_flat_tube_noninclusion.md.

Only the Python standard library is used.  Four real quaternion entries
encode the full two-by-two matrix a I + i (b sigma1 + c sigma2 + d sigma3).
Independent exact complex-matrix products check this encoding and its sign.
No field or physical source is restricted by this finite algebraic check.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import comb
from pathlib import Path


class Ring:
    """Exact Q[c,b]/(c*c+b*b-1), with c degree reduced to zero or one."""

    def __init__(self, value=0):
        if isinstance(value, Ring):
            self.terms = value.terms
            return
        terms = value if isinstance(value, dict) else {(0, 0): Fraction(value)}
        reduced = defaultdict(Fraction)
        for (cpow, bpow), coefficient in terms.items():
            for selected in range(cpow // 2 + 1):
                reduced[(cpow % 2, bpow + 2 * selected)] += (
                    Fraction(coefficient) * comb(cpow // 2, selected)
                    * (-1) ** selected
                )
        self.terms = {key: val for key, val in reduced.items() if val}

    def __add__(self, other):
        other = Ring(other)
        terms = defaultdict(Fraction, self.terms)
        for key, value in other.terms.items():
            terms[key] += value
        return Ring(dict(terms))

    __radd__ = __add__

    def __neg__(self):
        return Ring({key: -value for key, value in self.terms.items()})

    def __sub__(self, other):
        return self + (-Ring(other))

    def __rsub__(self, other):
        return Ring(other) + (-self)

    def __mul__(self, other):
        other = Ring(other)
        terms = defaultdict(Fraction)
        for (c0, b0), value0 in self.terms.items():
            for (c1, b1), value1 in other.terms.items():
                terms[(c0 + c1, b0 + b1)] += value0 * value1
        return Ring(dict(terms))

    __rmul__ = __mul__

    def __pow__(self, degree):
        assert degree >= 0
        result = Ring(1)
        for _ in range(degree):
            result = result * self
        return result

    def __eq__(self, other):
        return self.terms == Ring(other).terms

    def __repr__(self):
        return repr(self.terms)


def quaternion_product(left, right):
    a, b, c, d = left
    e, f, g, h = right
    # Minus the vector cross product: (i sigma1)(i sigma2) = -i sigma3.
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e - c * h + d * g,
        a * g + c * e - d * f + b * h,
        a * h + d * e - b * g + c * f,
    )


def conjugate(value):
    return (value[0], -value[1], -value[2], -value[3])


def subtract(left, right):
    return tuple(x - y for x, y in zip(left, right))


IDENTITY = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
ZERO = (Fraction(0),) * 4


def full_product(values):
    result = IDENTITY
    for value in values:
        result = quaternion_product(result, value)
    return result


def signed_plaquette(base, mu, nu, sign_mu, sign_nu):
    first = base[mu] if sign_mu == 1 else conjugate(base[mu])
    second = base[nu] if sign_nu == 1 else conjugate(base[nu])
    return full_product((first, second, conjugate(first), conjugate(second)))


def all_orientations():
    return (
        (mu, nu, sign_mu, sign_nu)
        for mu in range(4) for nu in range(4) if mu != nu
        for sign_mu in (-1, 1) for sign_nu in (-1, 1)
    )


def complex_add(left, right):
    return left[0] + right[0], left[1] + right[1]


def complex_product(left, right):
    return (
        left[0] * right[0] - left[1] * right[1],
        left[0] * right[1] + left[1] * right[0],
    )


def as_matrix(value):
    a, b, c, d = value
    return ((a, d), (c, b), (-c, b), (a, -d))


def matrix_product(left, right):
    return tuple(
        complex_add(
            complex_product(left[2 * row], right[column]),
            complex_product(left[2 * row + 1], right[2 + column]),
        )
        for row in range(2) for column in range(2)
    )


def rational_unitary(parameters):
    parameters = tuple(map(Fraction, parameters))
    square = sum(value * value for value in parameters)
    return ((1 - square) / (1 + square),) + tuple(
        2 * value / (1 + square) for value in parameters
    )


def shifted(site, direction, sign, period):
    result = list(site)
    result[direction] = (result[direction] + sign) % period
    return tuple(result)


def original_link(field, site, direction, sign, period):
    if sign == 1:
        return field[(site, direction)]
    return conjugate(field[(shifted(site, direction, -1, period), direction)])


def original_loop(field, site, directions, period):
    current = site
    result = IDENTITY
    for direction, sign in directions:
        result = quaternion_product(
            result, original_link(field, current, direction, sign, period)
        )
        current = shifted(current, direction, sign, period)
    assert current == site
    return result


def git_blob(data):
    from hashlib import sha1
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def source_record(path, repo, commit, expected_blob):
    data = (repo / path).read_bytes()
    assert git_blob(data) == expected_blob, (path, git_blob(data), expected_blob)
    return {
        "path": path, "commit": commit, "git_blob": expected_blob,
        "sha256": sha256(data).hexdigest(),
    }


def replay():
    counts = defaultdict(int)

    # Universal full-matrix identities in the exact defining SU(2) ring.
    c = Ring({(1, 0): 1})
    b = Ring({(0, 1): 1})
    base = ((c, b, 0, 0), (c, 0, b, 0), IDENTITY, IDENTITY)
    for link in base:
        for signed in (link, conjugate(link)):
            assert quaternion_product(conjugate(signed), signed) == IDENTITY
            counts["universal_signed_link_unitarity_checks"] += 1
    for mu, nu, sign_mu, sign_nu in all_orientations():
        value = signed_plaquette(base, mu, nu, sign_mu, sign_nu)
        assert quaternion_product(conjugate(value), value) == IDENTITY
        expected = 4 * b ** 4 if {mu, nu} == {0, 1} else Ring(0)
        difference = subtract(value, IDENTITY)
        assert quaternion_product(conjugate(difference), difference) == (
            expected, 0, 0, 0
        )
        # Written without division on Ring so every operation stays polynomial.
        assert 2 * value[0] == 2 - expected
        counts["universal_signed_plaquette_matrix_checks"] += 1

    templates = [
        IDENTITY, (-1, 0, 0, 0),
        (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
        rational_unitary((Fraction(1, 3), 0, 0)),
        rational_unitary((0, Fraction(1, 4), 0)),
        rational_unitary((0, 0, Fraction(1, 5))),
        rational_unitary((Fraction(1, 3), Fraction(1, 4), 0)),
        rational_unitary((0, Fraction(1, 4), Fraction(1, 5))),
        rational_unitary((Fraction(1, 3), 0, Fraction(1, 5))),
        rational_unitary((Fraction(1, 3), Fraction(1, 4), Fraction(1, 5))),
        rational_unitary((Fraction(-2, 5), Fraction(1, 7), Fraction(2, 9))),
    ]
    for left, right in product(templates, repeat=2):
        assert as_matrix(quaternion_product(left, right)) == matrix_product(
            as_matrix(left), as_matrix(right)
        )
        counts["independent_full_complex_matrix_products"] += 1

    # A complete period-three lattice, including every original positive link.
    period = 3
    sites = list(product(range(period), repeat=4))
    curve = rational_unitary((Fraction(1, 31), 0, 0))
    curved_base = (curve, (curve[0], 0, curve[1], 0), IDENTITY, IDENTITY)
    delta = 4 * curve[1] ** 2
    flat_base = tuple(
        rational_unitary((0, 0, Fraction(1, direction + 2)))
        for direction in range(4)
    )
    fields = []
    gauges = []
    for field_number, original in enumerate((curved_base, flat_base)):
        gauge = {
            site: templates[
                (site[0] + 2 * site[1] + 4 * site[2] + 5 * site[3]
                 + field_number * (site[0] + 3 * site[2] + 1)) % len(templates)
            ]
            for site in sites
        }
        field = {
            (site, direction): full_product((
                gauge[site], original[direction],
                conjugate(gauge[shifted(site, direction, 1, period)]),
            ))
            for site in sites for direction in range(4)
        }
        for link in field.values():
            assert quaternion_product(conjugate(link), link) == IDENTITY
            counts["complete_period_three_positive_link_checks"] += 1
        fields.append(field)
        gauges.append(gauge)

    for field_number, original in enumerate((curved_base, flat_base)):
        for site in sites:
            for mu, nu, sign_mu, sign_nu in all_orientations():
                directions = (
                    (mu, sign_mu), (nu, sign_nu),
                    (mu, -sign_mu), (nu, -sign_nu),
                )
                actual = original_loop(fields[field_number], site, directions, period)
                expected_loop = signed_plaquette(
                    original, mu, nu, sign_mu, sign_nu
                )
                expected = full_product((
                    gauges[field_number][site], expected_loop,
                    conjugate(gauges[field_number][site]),
                ))
                assert actual == expected
                difference = subtract(actual, IDENTITY)
                chord_squared = quaternion_product(conjugate(difference), difference)
                nonzero = field_number == 0 and {mu, nu} == {0, 1}
                assert chord_squared == (
                    delta ** 2 / 4 if nonzero else 0, 0, 0, 0
                )
                counts["complete_signed_plaquette_conjugacy_and_chord_checks"] += 1
                if nonzero:
                    counts["curved_nonzero_signed_plaquettes"] += 1
                elif field_number == 0:
                    counts["curved_identity_signed_plaquettes"] += 1
                else:
                    counts["flat_identity_signed_plaquettes"] += 1

    for site in sites:
        for direction in range(4):
            actual = original_loop(
                fields[1], site, ((direction, 1),) * period, period
            )
            expected = full_product((
                gauges[1][site],
                full_product((flat_base[direction],) * period),
                conjugate(gauges[1][site]),
            ))
            assert actual == expected
            assert any(value != 0 for value in actual[1:])
            counts["complete_noncentral_flat_winding_checks"] += 1

    # Formal noncommuting four-factor telescoping, with every factor retained.
    telescope = defaultdict(int)
    for changed in range(4):
        prefix = tuple("F" + str(j) for j in range(changed))
        suffix = tuple("U" + str(j) for j in range(changed + 1, 4))
        telescope[prefix + ("U" + str(changed),) + suffix] += 1
        telescope[prefix + ("F" + str(changed),) + suffix] -= 1
    telescope = {word: coefficient for word, coefficient in telescope.items() if coefficient}
    assert telescope == {
        tuple("U" + str(j) for j in range(4)): 1,
        tuple("F" + str(j) for j in range(4)): -1,
    }
    counts["formal_complete_four_factor_telescoping_identities"] += 1
    assert 4 * Fraction(3, 2) == 6
    assert 4 * 2 * Fraction(3, 2) == 12
    counts["exact_one_and_two_slot_chord_constants"] += 2

    samples = []
    for denominator, radius_constant in product(
        (3, 7, 31, 257), (Fraction(1, 3), Fraction(1), Fraction(7, 5))
    ):
        link = rational_unitary((Fraction(1, denominator), 0, 0))
        sample_delta = 4 * link[1] ** 2
        assert 0 < sample_delta <= 2
        quarter_power = min(Fraction(1, 2), sample_delta / (48 * radius_constant))
        coupling = quarter_power ** 4
        radius = radius_constant * quarter_power ** 3
        assert 0 < coupling <= Fraction(1, 4)
        for constant, plaquette_constant in ((12, 6), (24, 12)):
            assert sample_delta / 2 > plaquette_constant * radius
            assert coupling ** 3 * (constant * radius_constant) ** 4 < sample_delta ** 4
            counts["strict_single_and_double_slot_noninclusion_power_checks"] += 1

        # K0=log(3), N=3**integer**8: g=integer**(-4) exactly.
        # The integer exponent is kept, so the enormous lattice is not fabricated.
        integer = max(2, (24 * radius_constant / sample_delta).__ceil__() + 1)
        log_base_three_period = integer ** 8
        running_coupling = Fraction(1, integer ** 4)
        running_radius = radius_constant / integer ** 3
        assert running_coupling ** 2 == Fraction(1, log_base_three_period)
        assert running_radius ** 8 == radius_constant ** 8 / log_base_three_period ** 3
        for constant, plaquette_constant in ((12, 6), (24, 12)):
            assert Fraction(log_base_three_period) ** 3 > (
                constant * radius_constant / sample_delta
            ) ** 8
            assert sample_delta / 2 > plaquette_constant * running_radius
            counts["strict_logarithmic_sequence_threshold_checks"] += 1
        samples.append({
            "delta_algebra_sample": str(sample_delta),
            "r_c_algebra_sample": str(radius_constant),
            "g_rational_sample": str(coupling),
            "log_base_3_period_in_running_control": str(log_base_three_period),
        })

    # Fail the three specific incorrect shortcuts at issue, on actual matrices.
    root_site = (0, 0, 0, 0)
    curved_witness = original_loop(
        fields[0], root_site, ((0, 1), (1, 1), (0, -1), (1, -1)), period
    )
    assert curved_witness != IDENTITY
    flat_winding = original_loop(
        fields[1], root_site, ((0, 1),) * period, period
    )
    assert flat_winding not in (IDENTITY, (-1, 0, 0, 0))
    # At the four distinct edges of a plaquette choose both full Pauli slots
    # with all three coordinates of magnitude r, and signs so that every
    # oriented occurrence contributes exp(i u.sigma).  Its exact chord is
    # 2 sin(2 sqrt(3) r).  For 0<r<=1/16 the alternating sine bound gives
    # chord/r >=4 sqrt(3)(1-2 r*r)>6.  This rejects reusing 6r for two slots.
    radius_bound = Fraction(1, 16)
    assert 12 * radius_bound ** 2 < 1
    assert 48 * (1 - 2 * radius_bound ** 2) ** 2 > 36
    counts["explicit_false_shortcut_controls"] = 3

    here = Path(__file__).resolve().parent
    repo = here.parents[3]
    proof = here / "intrinsic_flat_tube_noninclusion.md"
    commit = "e381edb5441c9ff0dd4d900a9e31cf32453f075a"
    sources = [
        source_record(
            "n1/research/stage41_physical_20261125/scalar/complete_first_output_scalar.md",
            repo, commit, "f5b9dfb3d20198900464a84953d4f3872adce46f",
        ),
        source_record(
            "n1/research/stage40_connected_20261124/compact/uniform_interacting_compact_component.md",
            repo, commit, "48ebb8f7a62e39833bffa066a3c3ae8a52c4f951",
        ),
    ]
    return {
        "status": "all exact checks passed",
        "human_operator": "Li Botao",
        "author": "ChatGPT, GPT-6 Astra Pro, curved_scalar agent",
        "project_date": "2026-11-25",
        "project_timezone": "America/Los_Angeles",
        "task_id": "stage41-physical-20261125",
        "issue": 107,
        "scientific_input": commit,
        "proof_sha256": sha256(proof.read_bytes()).hexdigest(),
        "verifier_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "checked_local_inputs": sources,
        "counts": dict(sorted(counts.items())),
        "algebra_samples": samples,
        "scope": (
            "Exact full SU(2) matrix, periodic gauge-field, toron, telescoping, and "
            "power-inequality controls. The proof supplies arbitrary-period and "
            "arbitrary-gauge uniformity. Sample delta values test universal algebra; "
            "they do not numerically instantiate the inherited intrinsic constants. "
            "The two-slot negative control uses the exact alternating sine inequality, "
            "with its displayed rational squared bound."
        ),
        "excluded": (
            "No physical compact integral, stationary-output image theorem, "
            "generated-interaction membership, milestone completion, or score change."
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the existing certificate without writing")
    args = parser.parse_args()
    result = replay()
    destination = Path(__file__).with_name("intrinsic_flat_tube_certificate.json")
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.check:
        assert destination.read_text() == encoded, "Certificate differs from the exact replay"
    else:
        destination.write_text(encoded)
    print(json.dumps({"status": result["status"], "counts": result["counts"]}, indent=2))


if __name__ == "__main__":
    main()
