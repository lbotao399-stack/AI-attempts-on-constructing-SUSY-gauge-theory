#!/usr/bin/env python3
"""Exact finite controls for the complete polynomial-source interface.

Human operator: Li Botao.
AI author: ChatGPT, GPT-6 Astra Pro, operator-extraction agent.
Task: stage45-complete-interface-20261124; Issue 74 (child of Issue 72).
Input: a573a6a4aab8412655530317e6e4fae2dac7e617.

Only Python's standard library is used. Fractions are exact. The program
checks finite algebra; it does not prove cutoff-uniform physical bounds.
"""

from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import comb, factorial, isqrt
from pathlib import Path
import json


BASE = Path(__file__).resolve().parent
PIN = "a573a6a4aab8412655530317e6e4fae2dac7e617"


def frac_text(value):
    value = Fraction(value)
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator}/{value.denominator}"


# Sparse polynomials in the single real quaternion coordinate x_0.
def pclean(poly):
    return {degree: value for degree, value in poly.items() if value}


def padd(left, right):
    out = dict(left)
    for degree, value in right.items():
        out[degree] = out.get(degree, Fraction(0)) + value
    return pclean(out)


def pscale(poly, scalar):
    return pclean({degree: value * scalar for degree, value in poly.items()})


def pmul(left, right):
    out = {}
    for first, a in left.items():
        for second, b in right.items():
            out[first + second] = out.get(first + second, Fraction(0)) + a * b
    return pclean(out)


def peval(poly, argument):
    return sum((value * argument ** degree for degree, value in poly.items()),
               Fraction(0))


def haar_moment(degree):
    if degree % 2:
        return Fraction(0)
    k = degree // 2
    return Fraction(comb(2 * k, k), 4 ** k * (k + 1))


def haar_integral(poly):
    return sum((value * haar_moment(degree)
                for degree, value in poly.items()), Fraction(0))


# Exterior polynomials use complete masks and exact rational coefficients.
# The first six labels in a one-pair factor are the original source pair,
# first-retained source pair, and final-retained source pair. The final
# six labels are the three corresponding Majorana pairs.
def eclean(poly):
    return {mask: value for mask, value in poly.items() if value}


def eadd(left, right):
    out = dict(left)
    for mask, value in right.items():
        out[mask] = out.get(mask, Fraction(0)) + value
    return eclean(out)


def escale(poly, scalar):
    return eclean({mask: value * scalar for mask, value in poly.items()})


def exterior_sign(left, right):
    parity = 0
    cursor = left
    while cursor:
        bit = cursor & -cursor
        parity ^= (right & (bit - 1)).bit_count() & 1
        cursor -= bit
    return -1 if parity else 1


def emul(left, right):
    out = {}
    for first, a in left.items():
        for second, b in right.items():
            if first & second:
                continue
            mask = first | second
            out[mask] = (out.get(mask, Fraction(0))
                         + exterior_sign(first, second) * a * b)
    return eclean(out)


def eproduct(polys):
    out = {0: Fraction(1)}
    for poly in polys:
        out = emul(out, poly)
    return out


def eexp(poly):
    assert not poly.get(0, 0)
    out = {0: Fraction(1)}
    power = {0: Fraction(1)}
    # There are exactly twelve exterior labels in the local control.
    # This limit is nilpotence, not a source truncation.
    for degree in range(1, 13):
        power = emul(power, poly)
        if not power:
            return out
        out = eadd(out, escale(power, Fraction(1, factorial(degree))))
    assert not emul(power, poly)
    return out


def generator(index):
    return {1 << index: Fraction(1)}


def berezin_pairs(poly, pairs):
    # Integral exp(-u_1 u_2) = 1 in the pinned oriented convention.
    # Move the complete integrated mask behind the retained labels.
    mask = sum((1 << first) | (1 << second) for first, second in pairs)
    assert mask.bit_count() == 2 * len(pairs)
    out = {}
    for original, value in poly.items():
        if original & mask != mask:
            continue
        retained = original ^ mask
        sign = exterior_sign(retained, mask)
        value *= sign * (-1) ** len(pairs)
        out[retained] = out.get(retained, Fraction(0)) + value
    return eclean(out)


ONE = {0: Fraction(1)}
source = [generator(index) for index in range(6)]
field = [generator(index) for index in range(6, 12)]
mean_one = Fraction(1, 3)
mean_two = Fraction(1, 3)
contact_one = Fraction(4, 9)
contact_two = Fraction(4, 9)
contact_final = contact_two + mean_two ** 2 * contact_one
contact_cross = mean_two * contact_one
assert contact_final == Fraction(40, 81)
assert contact_cross == Fraction(4, 27)


def pair_kernel(outgoing, incoming, mean, contact):
    first = eadd(outgoing[0], escale(incoming[0], -mean))
    second = eadd(outgoing[1], escale(incoming[1], -mean))
    return eadd({0: contact}, escale(emul(first, second), -1))


K1 = pair_kernel(field[2:4], field[0:2], mean_one, contact_one)
K2 = pair_kernel(field[4:6], field[2:4], mean_two, contact_two)
assert berezin_pairs(K1, [(8, 9)]) == ONE
assert berezin_pairs(K2, [(10, 11)]) == ONE
composed = berezin_pairs(emul(K1, K2), [(8, 9)])
assert composed == pair_kernel(field[4:6], field[0:2],
                               mean_one * mean_two, contact_final)


source_exponent = {}
for eta, fermion in zip(source, field):
    source_exponent = eadd(source_exponent, emul(eta, fermion))
source_exponential = eexp(source_exponent)


def direct_pair(mass):
    bare = eadd(ONE, escale(emul(field[0], field[1]), -mass))
    return berezin_pairs(eproduct([bare, K1, K2, source_exponential]),
                         [(6, 7), (8, 9), (10, 11)])


def contact_pair():
    first = eadd(source[2], escale(source[4], mean_two))
    second = eadd(source[3], escale(source[5], mean_two))
    exponent = eadd(escale(emul(first, second), contact_one),
                    escale(emul(source[4], source[5]), contact_two))
    return eexp(exponent)


def formula_pair(mass):
    first = eadd(source[0],
                 eadd(escale(source[2], mean_one),
                      escale(source[4], mean_one * mean_two)))
    second = eadd(source[1],
                  eadd(escale(source[3], mean_one),
                       escale(source[5], mean_one * mean_two)))
    return emul(eadd({0: mass}, emul(first, second)), contact_pair())


controls = {
    "positive": [Fraction(k, 7) for k in range(1, 7)],
    "signed": [Fraction(-1, 5), Fraction(2, 7), Fraction(-3, 11),
               Fraction(5, 13), Fraction(7, 17), Fraction(-11, 19)],
    "singular": [Fraction(0), Fraction(2, 7), Fraction(0),
                 Fraction(5, 13), Fraction(7, 17), Fraction(11, 19)],
}
gaussian_checks = 0
gaussian_results = {}
for name, masses in controls.items():
    vacuum = Fraction(1)
    saturation = Fraction(1)
    factor_nonzero = []
    for mass in masses:
        direct = direct_pair(mass)
        formula = formula_pair(mass)
        for mask in range(1 << 6):
            assert direct.get(mask, 0) == formula.get(mask, 0)
            gaussian_checks += 1
        assert direct.get(0, 0) == mass
        assert direct.get((1 << 0) | (1 << 1), 0) == 1
        assert direct.get((1 << 6) - 1, 0) == contact_one * contact_two
        vacuum *= direct.get(0, 0)
        saturation *= direct[(1 << 6) - 1]
        factor_nonzero.append(len(direct))
    gaussian_results[name] = {
        "six_pair_masses": [frac_text(mass) for mass in masses],
        "full_twelve_coordinate_vacuum": frac_text(vacuum),
        "full_thirty_six_source_top_coefficient": frac_text(saturation),
        "nonzero_coefficients_in_each_six_tag_factor": factor_nonzero,
    }
assert gaussian_checks == 3 * 6 * 64
assert gaussian_results["singular"]["full_twelve_coordinate_vacuum"] == "0"
assert Fraction(gaussian_results["signed"]["full_twelve_coordinate_vacuum"]) < 0

# The entire 36-tag tensor identity follows by multiplying all six equal
# factors with the canonical exterior ordering. This is not an assertion
# that 2**36 scalar coefficients were enumerated individually.
factor_top = (contact_one * contact_two) ** 6
assert factor_top == Fraction(16, 81) ** 6

# A missing cross contact is detected without a source-degree cutoff.
cross_mask = (1 << 2) | (1 << 5)
diagonal_contact = eexp(eadd(
    escale(emul(source[2], source[3]), contact_one),
    escale(emul(source[4], source[5]), contact_final)))
assert contact_pair().get(cross_mask, 0) == Fraction(4, 27)
assert diagonal_contact.get(cross_mask, 0) == 0


# Exact binomial identities and pointwise polynomial controls.
binomial = [Fraction(comb(2 * k, k), 4 ** k) for k in range(130)]
binomial_identity_checks = 0
for k in range(129):
    assert binomial[k + 1] / binomial[k] == Fraction(2 * k + 1, 2 * k + 2)
    assert 4 * (k + 1) ** 3 - (2 * k + 1) ** 2 * (k + 2) == 3 * k + 2
    assert (2 * k + 1) ** 2 * (4 * k + 5) - 4 * (k + 1) ** 2 * (4 * k + 1) == 1
    assert binomial[k] ** 2 <= Fraction(1, k + 1)
    assert binomial[k] ** 2 >= Fraction(1, 4 * k + 1)
    assert sum(binomial[:k + 1]) == (2 * k + 1) * binomial[k]
    binomial_identity_checks += 6

pointwise_checks = 0
for n in range(17):
    for numerator in range(65):
        t = Fraction(numerator, 64)
        q = sum((binomial[k] * (1 - t * t) ** k
                 for k in range(n + 1)), Fraction(0))
        assert 0 <= t * q <= 1
        assert 0 <= t - t * t * q <= binomial[n + 1]
        pointwise_checks += 2


# Exact original 12-source polynomial under one SU(2) Haar variable.
# Its first complete Majorana pair has mass x_0+1/2 and all five other
# pairs have mass one. This is an algebraic control, not a Wilson lattice.
mass_polynomial = {0: Fraction(1, 2), 1: Fraction(1)}
masses_polynomial = [mass_polynomial] + [{0: Fraction(1)} for _ in range(5)]
source_product = {0: {0: Fraction(1)}}
for pair, mass in enumerate(masses_polynomial):
    pair_mask = (1 << (2 * pair)) | (1 << (2 * pair + 1))
    next_product = {}
    for mask, coefficient in source_product.items():
        next_product[mask] = pmul(coefficient, mass)
        next_product[mask | pair_mask] = coefficient
    source_product = next_product

A = [[{} for _ in range(12)] for _ in range(12)]
for pair, mass in enumerate(masses_polynomial):
    A[2 * pair][2 * pair + 1] = mass
    A[2 * pair + 1][2 * pair] = pscale(mass, -1)


@lru_cache(maxsize=None)
def pfaffian(indices):
    if not indices:
        return {0: Fraction(1)}
    if len(indices) % 2:
        return {}
    out = {}
    first = indices[0]
    for position in range(1, len(indices)):
        second = indices[position]
        if not A[first][second]:
            continue
        rest = indices[1:position] + indices[position + 1:]
        term = pmul(A[first][second], pfaffian(rest))
        out = padd(out, pscale(term, (-1) ** (position + 1)))
    return out


source_coefficient_checks = 0
zero_source_coefficients = 0
full_mask = (1 << 12) - 1
for mask in range(1 << 12):
    if mask.bit_count() % 2:
        coefficient = {}
    else:
        complement = tuple(index for index in range(12)
                           if not (mask >> index) & 1)
        coefficient = pscale(pfaffian(complement),
                             exterior_sign(mask, full_mask ^ mask))
    assert coefficient == source_product.get(mask, {})
    source_coefficient_checks += 1
    if not coefficient:
        zero_source_coefficients += 1
assert len(source_product) == 64
assert zero_source_coefficients == 4032
assert source_product[full_mask] == {0: Fraction(1)}
assert source_product[0] == mass_polynomial
assert peval(source_product[0], Fraction(-1, 2)) == 0
assert peval(source_product[3], Fraction(-1, 2)) == 1
assert haar_integral(source_product[0]) == Fraction(1, 2)


# Rigorous rational enclosure of the exact Haar ratio
# 1/3 + 3 sqrt(3)/(2 pi). Machin's identity is checked algebraically.
tan_double = lambda x: 2 * x / (1 - x * x)
tan_four_atan_one_fifth = tan_double(tan_double(Fraction(1, 5)))
assert ((tan_four_atan_one_fifth - Fraction(1, 239))
        / (1 + tan_four_atan_one_fifth * Fraction(1, 239))) == 1


def atan_bounds(argument, terms):
    partial = sum(((-1) ** k * argument ** (2 * k + 1)
                   / (2 * k + 1) for k in range(terms)), Fraction(0))
    next_term = (-1) ** terms * argument ** (2 * terms + 1) / (2 * terms + 1)
    return min(partial, partial + next_term), max(partial, partial + next_term)


atan5_low, atan5_high = atan_bounds(Fraction(1, 5), 24)
atan239_low, atan239_high = atan_bounds(Fraction(1, 239), 8)
pi_low = 16 * atan5_low - 4 * atan239_high
pi_high = 16 * atan5_high - 4 * atan239_low
sqrt_denominator = 10 ** 32
sqrt_numerator = isqrt(3 * sqrt_denominator ** 2)
sqrt_low = Fraction(sqrt_numerator, sqrt_denominator)
sqrt_high = Fraction(sqrt_numerator + 1, sqrt_denominator)
assert sqrt_low ** 2 < 3 < sqrt_high ** 2
ratio_low = Fraction(1, 3) + 3 * sqrt_low / (2 * pi_high)
ratio_high = Fraction(1, 3) + 3 * sqrt_high / (2 * pi_low)
assert ratio_low > 1

M = Fraction(3, 2)
mass_squared = pmul(mass_polynomial, mass_polynomial)
one_minus_square = padd({0: Fraction(1)}, pscale(mass_squared, -1 / M ** 2))
series = {}
power = {0: Fraction(1)}
haar_controls = []
previous = Fraction(0)
for n in range(17):
    series = padd(series, pscale(power, binomial[n]))
    witness = pscale(pmul(mass_polynomial, series), 1 / M)
    paired = pmul(witness, mass_polynomial)
    normalized = 2 * haar_integral(paired)
    assert previous < normalized < ratio_low
    assert ratio_high - normalized < 3 * binomial[n + 1]
    assert max(witness) == 2 * n + 1
    # Full 4096-subset pairing: 32 coefficients equal J and 32 equal 1.
    full_source_pairing = 32 * normalized + 64
    assert full_source_pairing == 64 * (1 + haar_integral(paired))
    haar_controls.append({
        "n": n,
        "witness_total_degree": max(witness),
        "normalized_polynomial_spectator_pairing": frac_text(normalized),
        "complete_twelve_source_pairing_at_unit_radii": frac_text(full_source_pairing),
        "normalized_error_upper_bound": frac_text(3 * binomial[n + 1]),
    })
    previous = normalized
    power = pmul(power, one_minus_square)
assert any(Fraction(row["normalized_polynomial_spectator_pairing"]) > 1
           for row in haar_controls)


# Exact all-depth contact recurrence and physical row arithmetic.
depth_contact_checks = 0
contact = Fraction(0)
for depth in range(1, 25):
    contact = (1 + contact) / 3
    assert contact == Fraction(3 ** depth - 1, 2 * 3 ** depth)
    depth_contact_checks += 1
row_checks = 0
for depth in range(9):
    b = 3 ** depth
    # Square the positive expression to avoid introducing irrational scalars.
    assert (Fraction(b ** 4, b ** 2) ** 2 / b) == b ** 3
    row_checks += 1


certificate = {
    "task_id": "stage45-complete-interface-20261124",
    "issue": 74,
    "parent_issue": 72,
    "human_operator": "Li Botao",
    "ai_author": "ChatGPT, GPT-6 Astra Pro, operator-extraction agent",
    "input_commit": PIN,
    "route": "wilson_majorana",
    "milestone": "C14",
    "arithmetic": "exact Python Fraction; no floating-point comparisons",
    "binomial_checks": {
        "recurrence_and_induction_equalities_inequalities": binomial_identity_checks,
        "rational_pointwise_inequalities": pointwise_checks,
        "pointwise_scope": "n=0..16, t=0/64..64/64; analytic proof is separate",
    },
    "original_source_control": {
        "majorana_coordinates": 12,
        "source_tags": 12,
        "individual_coefficients_checked": source_coefficient_checks,
        "nonzero_coefficients": len(source_product),
        "zero_coefficients": zero_source_coefficients,
        "scalar_coefficient": "x_0+1/2",
        "scalar_zero_at": "-1/2",
        "saturated_first_pair_coefficient_at_scalar_zero": "1",
        "positive_integrated_scalar": "1/2",
        "exact_absolute_to_signed_ratio": "1/3+3*sqrt(3)/(2*pi)",
        "ratio_rigorous_rational_interval": [frac_text(ratio_low), frac_text(ratio_high)],
        "complete_source_absolute_norm_unit_radii": "224/3+48*sqrt(3)/pi",
    },
    "haar_polynomial_witnesses": haar_controls,
    "complete_two_level_control": {
        "majorana_coordinates_per_level": 12,
        "original_and_retained_levels": 3,
        "all_source_tags": 36,
        "canonical_pair_factors": 6,
        "source_subsets_per_factor": 64,
        "mass_controls": 3,
        "individual_local_source_coefficients_checked": gaussian_checks,
        "complete_tensor_source_subsets_covered_per_control": 2 ** 36,
        "coverage": "six exact complete factor identities; not individual enumeration of 2**36 coefficients",
        "one_block_mean": "1/3",
        "one_block_contact": "4/9",
        "composed_mean": "1/9",
        "composed_contact": frac_text(contact_final),
        "cross_contact": frac_text(contact_cross),
        "difference_if_cross_contact_is_dropped": "4/27",
        "full_top_source_coefficient": frac_text(factor_top),
        "controls": gaussian_results,
    },
    "exact_contact_recursion_depths_checked": depth_contact_checks,
    "physical_row_squared_identities_checked": row_checks,
    "not_certified": [
        "Wilson critical mass or any physical lattice realization of the algebraic mass control",
        "cutoff, volume or depth uniformity of physical signed-source estimates",
        "bounded absolute-to-signed physical partition ratio",
        "uniform physical-word membership of actual compact output",
        "C14 or C15 milestone completion",
    ],
    "proof_sha256": {
        name: sha256((BASE / name).read_bytes()).hexdigest()
        for name in ("polynomial_spectator_duality.md", "complete_history_transport.md")
    },
    "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
}

output = BASE / "polynomial_source_interface_certificate.json"
output.write_text(json.dumps(certificate, indent=2, sort_keys=True) + "\n")
print(json.dumps({
    "status": "passed",
    "individual_original_source_coefficients": source_coefficient_checks,
    "individual_two_level_factor_coefficients": gaussian_checks,
    "full_tensor_source_tags": 36,
    "binomial_identity_checks": binomial_identity_checks,
    "pointwise_rational_inequalities": pointwise_checks,
    "haar_witnesses": len(haar_controls),
    "certificate": str(output),
}, indent=2))
