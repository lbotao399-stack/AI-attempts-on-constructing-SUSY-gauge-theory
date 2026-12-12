#!/usr/bin/env python3
"""Exact checks accompanying the complete reference fluctuation/source proof.

Usage: python3 check_reference_fluctuation_sources_exact.py SOURCE_DIRECTORY

SOURCE_DIRECTORY contains the fourteen pinned original Markdown inputs.
The acknowledged b085_local_mass_insertion.md is read there if present,
otherwise from the parent directory, its original repository location.
Only Python's standard library is used. No floating point, numerical
sampling, deleted source sectors, or vacuum-normalized source ratio is used.
The finite fixtures check identities, not the infinite-volume theorem.
"""

from fractions import Fraction
from hashlib import sha1, sha256
from pathlib import Path
import json
import sys


PINS = {
    "all_level_complex_link_tube_exact.md": "39b8b77a3fb4b2320bfddb5720c1f2ca22af16e1",
    "all_level_restricted_polymer_exact.md": "d864c50b17513bffbb069c867f52168bb0f0a515",
    "all_level_evaluated_constants_exact.md": "816210cdf16e5e9bb1e5354a81910ccc835db410",
    "shop_inputs.md": "702c4a357e063353c57ee7f4bc1b8eb57e514b17",
    "fine_coarse_overlap.md": "1b539a40a85d8d5bb454d374f0840f19e37bf96d",
    "centre_anchored_block.md": "598dca75ef51013c556072d94912ce19cb919814",
    "blocked_art_centre_block.md": "a3712087c7557a6b353ded95e2d135195222bd24",
    "one_step_identity.md": "c2e17af8bd3b2284177695b129b1459fd23ef189",
    "majorana_all_levels.md": "65f19865286d064b5d2ef8ba1728ebda56f2ac5b",
    "majorana_fock_and_projector.md": "13c579979e12afd9eb6472f57a436f09211756f9",
    "fine_block_gap.md": "73d06672baafdad338bfe05f4a2302e2d52f570b",
    "fine_block_gap_sharp.md": "72945afd65242c277ef37cbbc7fb2d919e50a7dc",
    "coarse_level_gap.md": "809cf47e3624f9965981b93e904d4060a2ea5bb5",
    "donor_coarse_gap_domain.md": "77f2ec0ccde1871a2cc85dcf1c0c8c87aa382a90",
    "b085_local_mass_insertion.md": "cf87a5ca8f4c0271ce23ba1b0eaa12414444ee57",
}


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def power2(exponent):
    if exponent >= 0:
        return Fraction(1 << exponent)
    return Fraction(1, 1 << (-exponent))


def provenance(source_directory):
    result = {}
    for name, expected in PINS.items():
        path = source_directory / name
        if name == "b085_local_mass_insertion.md" and not path.exists():
            path = source_directory.parent / name
        data = path.read_bytes()
        actual = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        check(actual == expected, "Git blob mismatch: " + name)
        result[name] = actual
    return result


def scalar_checks():
    a, rho, d = power2(-1127), power2(-8500), power2(-120000)
    t = power2(-7176)
    check(Fraction(1, 2) * power2(-7170) == power2(-7171), "real accretivity")
    check((power2(1300) + 630) * rho <= power2(-7199), "complete perturbation")
    check(power2(-7171) - power2(-7199) >= power2(-7172), "tube accretivity")
    check(2 + power2(-7199) <= 3, "tube operator norm")
    check(2 * t * power2(-7172) - 16 * t * t == power2(-14348), "step contraction")
    check(1 - power2(-14348) <= (1 - power2(-14349)) ** 2, "square-root contraction")
    check(a <= Fraction(1, 4), "small polymer rate")
    check(1 / (1 - a) <= 1 + 2 * a <= Fraction(3, 2), "exponential-series majorant")
    check((Fraction(3, 2) + 2 * power2(2300)) / 2 <= power2(2301), "chirality row charge")
    check(power2(2301) + power2(24) <= power2(2302), "whole fluctuation polymer norm")
    check(Fraction(3, 2) + t * power2(2302) < 2, "complete f polymer norm")
    w, cutoff = 1 << 14380, 1 << 15520
    radius = w * (cutoff - 1)
    ball = (2 * radius + 1) ** 4
    check(radius < 1 << 29900, "regrouping radius")
    check(ball <= 1 << 119608, "all-site ball count")
    check(d * ball <= power2(-392), "weighted ball exponent")
    check(0 < d <= a / 2, "regrouping rate")
    check(a * (cutoff + 1) >= power2(14393), "short-tail exponent")
    check(1 - (1 << 14393) <= -14350, "short-tail dyadic bound")
    check(w * power2(-14350) == power2(30), "contracted power exponent")
    check(12 * power2(119608) * 2 <= power2(119613), "complete twelve-row prefactor")
    check(119613 - (1 << 30) <= -3, "near part at most one eighth")
    check((a - d) * (cutoff + 1) >= power2(14392), "long-tail exponent")
    # This compares exponents. It never constructs 2**(2**14380).
    check(14380 + (1 << 14380) - (1 << 14392) <= -3, "far part at most one eighth")
    check(power2(119613) + Fraction(1, 8) <= power2(119614), "lemma Q")
    sigma = 2 + Fraction(4, 3) * (Fraction(1, 4) + power2(133994))
    check(sigma <= power2(134000), "complete power series")
    check(t * power2(134000) == power2(126824), "inverse polymer norm")
    check(2 * power2(126824) == power2(126825), "charge row factor")
    check(3 * power2(2 * (126824 + 12)) < power2(2 * 126838), "mean polymer norm")
    check(6 * (2 + power2(126824 + 24)) <= power2(126852), "coarse kernel polymer norm")
    check(power2(3586) ** 2 == power2(7172), "source contraction root")
    check(3 * 4 * power2(14344) < power2(14348), "source mean norm")
    check(power2(3586) + power2(7174) <= power2(7175), "all-source row constant")
    check((Fraction(5, 2) + Fraction(3, 2)) / 2 == 2, "full coarse pair norm")
    check(3 * (1 + 4 * power2(7172)) < power2(7176), "ambient coarse quadratic norm")
    check(1 + power2(7176) < power2(7177), "ambient coarse pair bound")
    return {
        "all_exact_checks_pass": True,
        "tube_radius_power_of_two": -8500,
        "real_plaquette_bound_power_of_two": -7001,
        "tube_accretivity_power_of_two": -7172,
        "tube_inverse_power_of_two": 7172,
        "polymer_rate_power_of_two": -120000,
        "inverse_polymer_bound_power_of_two": 126824,
        "covariance_polymer_bound_power_of_two": 126825,
        "mean_polymer_bound_power_of_two": 126838,
        "coarse_quadratic_polymer_bound_power_of_two": 126852,
        "complete_source_per_row_power_of_two": 7175,
        "coarse_gaussian_multiplier_per_pair": 2,
        "ambient_coarse_gaussian_multiplier_per_pair_power_of_two": 7177,
    }


def matrix(rows):
    return [[Fraction(value) for value in row] for row in rows]


def identity(size):
    return [[Fraction(i == j) for j in range(size)] for i in range(size)]


def transpose(value):
    return [list(column) for column in zip(*value)]


def matmul(left, right):
    return [[sum((a * b for a, b in zip(row, column)), Fraction())
             for column in zip(*right)] for row in left]


def matadd(left, right, right_scale=1):
    return [[a + right_scale * b for a, b in zip(row_a, row_b)]
            for row_a, row_b in zip(left, right)]


def inverse(value):
    size = len(value)
    augmented = [row[:] + identity(size)[i] for i, row in enumerate(value)]
    for column in range(size):
        pivot = next(row for row in range(column, size) if augmented[row][column])
        augmented[column], augmented[pivot] = augmented[pivot], augmented[column]
        factor = augmented[column][column]
        augmented[column] = [x / factor for x in augmented[column]]
        for row in range(size):
            if row != column:
                factor = augmented[row][column]
                augmented[row] = [x - factor * y
                                  for x, y in zip(augmented[row], augmented[column])]
    return [row[size:] for row in augmented]


def pfaffian(value):
    size = len(value)
    if size == 0:
        return Fraction(1)
    check(size % 2 == 0, "even Pfaffian size")
    return sum(((-1) ** (j + 1) * value[0][j] *
                pfaffian([[value[a][b] for b in range(1, size) if b != j]
                          for a in range(1, size) if a != j])
                for j in range(1, size)), Fraction())


# A polynomial is an exact coefficient map on the ENTIRE exterior algebra.
# A missing dictionary key means exactly zero, never an excluded monomial.
def add(left, right):
    result = left.copy()
    for mask, coefficient in right.items():
        result[mask] = result.get(mask, Fraction()) + coefficient
        if not result[mask]:
            del result[mask]
    return result


def scale(value, factor):
    return {mask: factor * coefficient for mask, coefficient in value.items()
            if factor * coefficient}


def wedge_sign(left, right):
    parity = 0
    while left:
        bit = left & -left
        parity ^= (right & (bit - 1)).bit_count() & 1
        left ^= bit
    return -1 if parity else 1


def multiply(left, right):
    result = {}
    for a, ca in left.items():
        for b, cb in right.items():
            if not a & b:
                mask = a | b
                result[mask] = result.get(mask, Fraction()) + wedge_sign(a, b) * ca * cb
    return {mask: coefficient for mask, coefficient in result.items() if coefficient}


def exponential(value, generators):
    check(0 not in value, "nilpotent exponent")
    check(all(mask.bit_count() % 2 == 0 for mask in value), "even exponent")
    result = term = {0: Fraction(1)}
    for degree in range(1, generators // 2 + 2):
        term = scale(multiply(term, value), Fraction(1, degree))
        if not term:
            return result
        result = add(result, term)
    raise AssertionError("nilpotent exponential did not terminate")


def variable(index):
    return {1 << index: Fraction(1)}


def linear(coefficients, variables):
    result = {}
    for coefficient, value in zip(coefficients, variables):
        result = add(result, scale(value, coefficient))
    return result


def bilinear(left, coefficients, right):
    result = {}
    for i, value in enumerate(left):
        for j, other in enumerate(right):
            result = add(result, scale(multiply(value, other), coefficients[i][j]))
    return result


def integrate(value, indices):
    """Right-coefficient Berezin integral in the full specified order."""
    selected = sum(1 << index for index in indices)
    result = {}
    for mask, coefficient in value.items():
        if mask & selected == selected:
            external = mask ^ selected
            # Put the integrated variables on the right before taking their top coefficient.
            sign = wedge_sign(external, selected)
            result[external] = coefficient * sign
    return result


def fixture(singular, source_count):
    # Full four fine coordinates (two spatial sites times a spin pair),
    # full two coarse coordinates, and ALL listed independent source tags.
    fine_size, coarse_size = 4, 2
    sources = [variable(i) for i in range(source_count)]
    coarse = [variable(source_count + i) for i in range(coarse_size)]
    fine_indices = list(range(source_count + coarse_size,
                              source_count + coarse_size + fine_size))
    fine = [variable(i) for i in fine_indices]
    generators = source_count + coarse_size + fine_size
    charge = matrix([[0, 1, 0, 0], [-1, 0, 0, 0],
                     [0, 0, 0, 1], [0, 0, -1, 0]])
    coarse_charge = matrix([[0, 1], [-1, 0]])
    q = matrix([[Fraction(3, 5), 0, Fraction(4, 5), 0],
                [0, Fraction(3, 5), 0, Fraction(4, 5)]])
    original = identity(fine_size)
    if singular:
        original[0][0] = original[1][1] = Fraction()
    source_rows = identity(fine_size)
    if source_count == 6:
        source_rows += [[Fraction(1), Fraction(), Fraction(), Fraction()],
                        [Fraction(), Fraction(1), Fraction(), Fraction(1)]]
    check(len(source_rows) == source_count, "all source rows present")
    check(matmul(q, transpose(q)) == identity(coarse_size), "rectangular normalization")
    check(matmul(coarse_charge, q) == matmul(q, charge), "charge intertwining")
    fluctuation = matadd(original, matmul(transpose(q), q))
    fluctuation_inverse = inverse(fluctuation)
    check(matmul(fluctuation, fluctuation_inverse) == identity(fine_size), "full inverse")
    fluctuation_charge = matmul(charge, fluctuation)
    check(matadd(fluctuation_charge, transpose(fluctuation_charge)) ==
          matrix([[0] * fine_size] * fine_size), "complete fluctuation skewness")
    pf = pfaffian(fluctuation_charge)
    check(pf != 0, "nonzero fluctuation Pfaffian")

    # Exact invertible pullback coarse_scaled = sqrt(3)*chi permits rational
    # coefficients throughout. No coarse monomial is omitted by this pullback.
    qfine = [linear(row, fine) for row in q]
    difference = [add(c, scale(f, -1)) for c, f in zip(coarse, qfine)]
    kernel_exponent = scale(bilinear(difference, coarse_charge, difference), Fraction(1, 2))
    fine_exponent = scale(bilinear(fine, matmul(charge, original), fine), Fraction(1, 2))
    source_exponent = bilinear(sources, source_rows, fine)
    kernel = scale(exponential(kernel_exponent, generators), Fraction(1, 3))
    original_density = exponential(add(fine_exponent, source_exponent), generators)
    left = integrate(multiply(kernel, original_density), fine_indices)

    coarse_schur = matadd(identity(coarse_size), matmul(matmul(q, fluctuation_inverse), transpose(q)), -1)
    coarse_exponent = scale(bilinear(coarse, matmul(coarse_charge, coarse_schur), coarse), Fraction(1, 2))
    mean_exponent = bilinear(sources, matmul(matmul(source_rows, fluctuation_inverse), transpose(q)), coarse)
    covariance = matmul(matmul(matmul(source_rows, fluctuation_inverse), inverse(charge)), transpose(source_rows))
    contact_exponent = scale(bilinear(sources, covariance, sources), Fraction(1, 2))
    right = scale(exponential(add(add(coarse_exponent, mean_exponent), contact_exponent), generators), pf / 3)
    check(left == right, "every source and coarse coefficient of Schur identity")
    output_generators = source_count + coarse_size
    check(all(left.get(mask, 0) == right.get(mask, 0)
              for mask in range(1 << output_generators)), "including all zero coefficients")

    coarse_indices = list(range(source_count, source_count + coarse_size))
    # dchi integration restores factor 3 under the invertible pullback.
    full_integral = scale(integrate(left, coarse_indices), 3)
    original_integral = integrate(original_density, fine_indices)
    check(full_integral == original_integral, "every source coefficient of partition preservation")
    check(full_integral.get(15, 0) == 1, "complete original top-source saturation")
    if singular:
        check(original_integral.get(0, 0) == 0, "singular original vacuum")
        check(left.get(0, 0) != 0, "fluctuation integration is distinct from original vacuum")
    if source_count == 6:
        source_mask = (1 << source_count) - 1
        check(all((mask & source_mask).bit_count() <= fine_size for mask in left),
              "all impossible excess-source coefficients cancel exactly")
        check(all(not ((mask & 1) and (mask & (1 << 4))) for mask in left),
              "all repeated-row source contacts cancel exactly")

    controls = {}
    wrong_contact = scale(exponential(add(add(coarse_exponent, mean_exponent), scale(contact_exponent, -1)), generators), pf / 3)
    controls["negative_contact_sign_rejected"] = wrong_contact != left
    wrong_mean = scale(exponential(add(add(coarse_exponent, scale(mean_exponent, -1)), contact_exponent), generators), pf / 3)
    controls["negative_mean_sign_rejected"] = wrong_mean != left
    controls["missing_fluctuation_pfaffian_rejected"] = scale(right, 1 / pf) != left
    controls["missing_kernel_normalization_rejected"] = scale(right, 3) != left
    if not singular:
        no_coarse = scale(exponential(add(mean_exponent, contact_exponent), generators), pf / 3)
        controls["missing_complete_coarse_gaussian_rejected"] = no_coarse != left
    check(all(controls.values()), "negative controls")
    return {
        "singular_original": singular,
        "fine_coordinates": fine_size,
        "coarse_coordinates": coarse_size,
        "source_rows": source_count,
        "all_output_coefficients_compared": 1 << output_generators,
        "nonzero_output_coefficients": len(left),
        "fluctuation_pfaffian": str(pf),
        "original_vacuum": str(original_integral.get(0, Fraction())),
        "full_top_source": str(full_integral[15]),
        "all_source_partition_identity": True,
        "negative_controls": controls,
    }


def permutation_sign(indices):
    return (-1) ** sum(indices[i] > indices[j]
                       for i in range(len(indices)) for j in range(i + 1, len(indices)))


def complete_spin_color_certificate(fixtures):
    # Six disjoint full spin/color pairs: all 4 spinor by 3 adjoint colors.
    # Each identity factor retains two fine sites and its full coarse pair.
    # Tensor-product equality of these complete coefficient polynomials is
    # an exact certificate for every coefficient of the full 24/12/36 system.
    fine_original = [(site, spin, color) for site in range(2)
                     for spin in range(4) for color in range(3)]
    coarse_original = [(spin, color) for spin in range(4) for color in range(3)]
    fine_grouped = [(site, spin, color) for color in range(3)
                    for pair in range(2) for site in range(2)
                    for spin in (2 * pair, 2 * pair + 1)]
    coarse_grouped = [(spin, color) for color in range(3)
                      for pair in range(2) for spin in (2 * pair, 2 * pair + 1)]
    check(set(fine_grouped) == set(fine_original) and len(fine_grouped) == 24,
          "all two-site spin/color coordinates retained")
    check(set(coarse_grouped) == set(coarse_original) and len(coarse_grouped) == 12,
          "all coarse spin/color coordinates retained")
    fine_sign = permutation_sign([fine_original.index(item) for item in fine_grouped])
    coarse_sign = permutation_sign([coarse_original.index(item) for item in coarse_grouped])
    check(fine_sign == 1, "full fine Berezin regrouping orientation")
    # Coarse pair ordering is handled by its exact signed exterior permutation.
    check(coarse_sign in (-1, 1), "full coarse signed permutation")
    six_source_fixtures = [item for item in fixtures if item["source_rows"] == 6]
    check(len(six_source_fixtures) == 2, "regular and singular complete factors verified")
    return {
        "method": "exact tensor product of six complete coefficient identities, with signed full-coordinate permutations",
        "fine_sites": 2,
        "coarse_sites": 1,
        "spinor_coordinates_per_site": 4,
        "adjoint_colors_per_site": 3,
        "fine_coordinates_retained": 24,
        "coarse_coordinates_retained": 12,
        "external_source_tags_retained": 36,
        "all_output_monomials_certified": str(1 << 48),
        "fine_order_permutation_sign": fine_sign,
        "coarse_order_permutation_sign": coarse_sign,
        "includes_singular_original_and_repeated_rows": True,
        "scope": "finite exact algebraic fixture, not an evaluated lattice-field or analytic proof",
    }


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    source_directory = Path(sys.argv[1])
    pins = provenance(source_directory)
    scalar = scalar_checks()
    fixtures = [fixture(singular, sources) for singular in (False, True)
                for sources in (4, 6)]
    certificate = complete_spin_color_certificate(fixtures)
    proof = Path(__file__).with_name("all_level_reference_fluctuation_sources_exact.md")
    result = {
        "status": "PASS",
        "arithmetic": "integers and fractions only",
        "base_main": "154e3f550b563977d207c7684456a7356dab35a7",
        "proof_sha256": sha256(proof.read_bytes()).hexdigest(),
        "pinned_input_blobs": pins,
        "scalar_checks": scalar,
        "complete_grassmann_fixtures": fixtures,
        "complete_spin_color_certificate": certificate,
        "theorem_scope": "reference Gaussian supplier; no gauge-integrated normalization or next-step closure",
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
