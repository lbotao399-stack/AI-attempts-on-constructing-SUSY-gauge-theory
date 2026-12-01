"""Independent exact review of the full physical Wilson Ward compiler.

Reviewer: ChatGPT GPT-6 Astra Pro / quartic_full_space_review.
The nearly saturated coefficients below are coefficients of the original
15,552-generator polynomial. Every other coordinate is supplied by its
actual original source; no smaller theory replaces the physical matrix.
No Haar integral or physical Ward-root certificate is evaluated.
"""

from functools import lru_cache
from hashlib import sha1, sha256
import importlib.util
import json
from pathlib import Path
import sys

import sympy as sp


HERE = Path(__file__).resolve().parent


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    sys.modules[name] = value
    spec.loader.exec_module(value)
    return value


adapter = module('independently_reviewed_certificate_adapter', HERE / 'certificate_adapter.py')
program = adapter.model.WilsonWardProgram(6, 2)

# Reconstruct the pinned Clifford frame independently with exact 2x2 blocks.
pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
         sp.diag(1, -1)]
epsilon = sp.Matrix([[0, 1], [-1, 0]])
gamma = [sp.diag(1, 1, -1, -1)] + [
    sp.BlockMatrix([[sp.zeros(2), sp.I * sigma],
                    [-sp.I * sigma, sp.zeros(2)]]).as_explicit()
    for sigma in pauli]
charge = sp.BlockMatrix([[sp.zeros(2), epsilon], [epsilon, sp.zeros(2)]]).as_explicit()
reality = gamma[1] * gamma[3]
color_reality = sp.kronecker_product(sp.eye(3), reality)


def exact_complex(value):
    return sp.Rational(value[0].numerator, value[0].denominator) + sp.I * sp.Rational(
        value[1].numerator, value[1].denominator)


def exact_matrix(value):
    return sp.Matrix([[exact_complex(entry) for entry in row] for row in value])


@lru_cache(None)
def direct_adjoint(quaternion):
    fundamental = quaternion[0] * sp.eye(2) - sp.I * sum(
        (quaternion[index + 1] * pauli[index] for index in range(3)), sp.zeros(2))
    generators = [-sp.I * sigma / 2 for sigma in pauli]
    result = sp.Matrix([[-2 * sp.trace(generators[first] * fundamental
                                     * generators[second] * fundamental.H)
                         for second in range(3)] for first in range(3)])
    return result.applyfunc(sp.expand)


links = []
for site in program.sites():
    for direction in range(4):
        axis = (site[0] + site[1] + 2 * site[2] + 3 * site[3] + direction) % 3
        sign = (-1) ** (site[0] + 2 * site[1] + site[2] + direction)
        quaternion = [sp.Rational(3, 5), 0, 0, 0]
        quaternion[axis + 1] = sign * sp.Rational(4, 5)
        links.append(tuple(quaternion))


def direct_majorana_entry(first, second, mass):
    first_site, second_site = program.coordinate_site(first), program.coordinate_site(second)
    first_color, first_spinor = (first % 12) // 4, first % 4
    second_color, second_spinor = (second % 12) // 4, second % 4
    result = sp.Integer(0)
    if first_site == second_site and first_color == second_color:
        result += (mass + 4) * charge[first_spinor, second_spinor]
    for direction in range(4):
        if second_site == program.neighbor(first_site, direction):
            rotation = direct_adjoint(links[program.link_index(first_site, direction)])
            result -= sp.Rational(program.spinor_seam(first_site, direction), 2) * (
                charge * (sp.eye(4) - gamma[direction]))[first_spinor, second_spinor] * (
                rotation[first_color, second_color])
        if second_site == program.neighbor(first_site, direction, -1):
            rotation = direct_adjoint(links[program.link_index(second_site, direction)])
            result -= sp.Rational(program.spinor_seam(second_site, direction), 2) * (
                charge * (sp.eye(4) + gamma[direction]))[first_spinor, second_spinor] * (
                rotation[second_color, first_color])
    return sp.expand(result)


def evaluate(polynomial, mass):
    result = 0
    for (mass_degree, variables), coefficient in polynomial.items():
        value = exact_complex(coefficient) * mass ** mass_degree
        for variable in variables:
            value *= links[variable // 4][variable % 4]
        result += value
    return sp.expand(result)


def direct_complement_berezin(complement, mass):
    """Multiply the actual finite Grassmann exponential without a Pfaffian."""
    polynomial = {0: sp.Integer(1)}
    for first in range(len(complement)):
        for second in range(first + 1, len(complement)):
            coefficient = -direct_majorana_entry(complement[first], complement[second], mass)
            if coefficient == 0:
                continue
            added = (1 << first) | (1 << second)
            updated = dict(polynomial)
            for mask, value in polynomial.items():
                if mask & added:
                    continue
                inversions = (mask >> (first + 1)).bit_count() + (mask >> (second + 1)).bit_count()
                key = mask | added
                updated[key] = sp.expand(updated.get(key, 0) + (-1) ** inversions * value * coefficient)
                if updated[key] == 0:
                    del updated[key]
            polynomial = updated
    return polynomial.get((1 << len(complement)) - 1, sp.Integer(0))


def run():
    assert [exact_matrix(value) for value in adapter.model.GAMMA] == gamma
    assert exact_matrix(adapter.model.CHARGE) == charge
    assert reality.det() == 1
    assert reality.conjugate() == reality and reality.T * reality == sp.eye(4)
    assert reality * charge == charge * reality
    assert reality * (charge * gamma[0]) == (charge * gamma[0]) * reality
    for value in gamma:
        assert value.conjugate() == reality.T * value * reality

    # Independent source-row and scalar-contraction covariance for every
    # original electric and magnetic plane, retaining all spin/color entries.
    curvature = [[sp.Rational(1 + 3 * plane + color, 7 + plane)
                  for color in range(3)] for plane in range(6)]
    row_checks = 0
    source_rows = {}
    for current in ['chi', 'S0', 'T0']:
        blocks = []
        for color in range(3):
            block = sp.zeros(4)
            for plane, (first, second) in enumerate(adapter.model.PLANES):
                if current == 'T0':
                    if first != 0:
                        continue
                    spin = gamma[second]
                else:
                    spin = gamma[first] * gamma[second]
                    if current == 'S0':
                        spin *= gamma[0]
                block += curvature[plane][color] * spin
            blocks.append(block)
        source_rows[current] = sp.Matrix.hstack(*blocks)
        assert source_rows[current].conjugate() == reality.T * source_rows[current] * color_reality
        original = adapter.model.current_rows(curvature, current)
        assert exact_matrix(original) == source_rows[current]
        for trace in [charge, charge * gamma[0]]:
            tensor = (source_rows[current].T * trace.T * source_rows['chi']).applyfunc(sp.expand)
            assert (tensor.conjugate() - color_reality.T * tensor * color_reality).applyfunc(sp.expand) == sp.zeros(12)
            row_checks += 1

    expansion = adapter.WilsonPolynomialExpander(program, maximum_operations=20000000,
                                                 maximum_terms=100000)
    entry_checks = 0
    # Full 12x12 blocks at an ordinary site and both sides of the temporal seam.
    for site in [(0, 0, 0, 0), (5, 0, 0, 0), (2, 1, 3, 4)]:
        neighbors = [site] + [program.neighbor(site, direction, step)
                              for direction in range(4) for step in [1, -1]]
        for neighbor in neighbors:
            for first_internal in range(12):
                for second_internal in range(12):
                    first = 12 * program.site_index(site) + first_internal
                    second = 12 * program.site_index(neighbor) + second_internal
                    polynomial = expansion.matrix_entry(first, second)
                    for mass in [sp.Rational(-1, 2592), sp.Rational(1, 7)]:
                        assert evaluate(polynomial, mass) == direct_majorana_entry(first, second, mass)
                        entry_checks += 1

    origin = 0
    forward = 12 * program.site_index((1, 0, 0, 0))
    seam = 12 * program.site_index((5, 0, 0, 0))
    spatial = 12 * program.site_index((0, 1, 0, 0))
    other = 12 * program.site_index((0, 0, 1, 0))
    complements = [(), (origin, origin + 3), (origin + 3, seam), (origin, spatial),
                   (origin, origin + 1, origin + 2, origin + 3),
                   (origin, origin + 3, seam, seam + 3),
                   (origin, origin + 3, spatial + 5, spatial + 6, other + 8, other + 11),
                   tuple(range(origin, origin + 4)) + tuple(range(forward, forward + 4))]
    coefficient_records = []
    for complement in complements:
        complement = tuple(sorted(complement))
        excluded = set(complement)
        insertion = tuple(index for index in range(program.majorana_dimension) if index not in excluded)
        polynomial = expansion.original_source_coefficient(insertion)
        shuffle_sign = (-1) ** (sum(insertion) - len(insertion) * (len(insertion) - 1) // 2)
        orientation = (-1) ** (3 * program.volume)
        values = []
        for mass in [sp.Rational(0), sp.Rational(-1, 2592)]:
            expected = shuffle_sign * orientation * direct_complement_berezin(complement, mass)
            assert evaluate(polynomial, mass) == expected
            values.append(str(expected))
        swapped = (insertion[1], insertion[0]) + insertion[2:]
        swapped_polynomial = expansion.original_source_coefficient(swapped)
        assert swapped_polynomial == expansion.ring.scale(polynomial, -1)
        coefficient_records.append({'complement': list(complement), 'original_source_degree': len(insertion),
                                    'polynomial_terms': len(polynomial),
                                    'values_at_mass_zero_and_minus_one_over_2592': values})

    # A genuine singular full Wilson background at N=6,m=0: all spatial
    # links are one, while every temporal seam link is -i sigma_1. The original
    # antiperiodic sign cancels its adjoint sign on colors two and three.
    singular_links = [(sp.Integer(1), 0, 0, 0)] * program.link_count
    for site in program.sites():
        if site[0] == program.period - 1:
            singular_links[program.link_index(site, 0)] = (0, sp.Integer(1), 0, 0)
    kernel_rows_checked = 0
    cached_blocks = {}
    for site in program.sites():
        time_class = site[0] if site[0] in {0, 5} else 1
        if time_class not in cached_blocks:
            action = 4 * sp.eye(12)
            for direction in range(4):
                tail = program.neighbor(site, direction, -1)
                outgoing = direct_adjoint(singular_links[program.link_index(site, direction)])
                incoming = direct_adjoint(singular_links[program.link_index(tail, direction)])
                action -= sp.Rational(program.spinor_seam(site, direction), 2) * sp.kronecker_product(
                    outgoing, sp.eye(4) - gamma[direction])
                action -= sp.Rational(program.spinor_seam(tail, direction), 2) * sp.kronecker_product(
                    incoming.T, sp.eye(4) + gamma[direction])
            cached_blocks[time_class] = action
        for column in range(4, 12):
            assert cached_blocks[time_class][:, column] == sp.zeros(12, 1)
            kernel_rows_checked += 12
    saturated = expansion.original_source_coefficient(tuple(range(program.majorana_dimension)))
    assert saturated == {(0, ()): adapter.model.ONE}

    # The orientation for an odd compatible volume remains in the exact oracle.
    odd_program = adapter.model.WilsonWardProgram(9, 3)
    odd_expansion = adapter.WilsonPolynomialExpander(odd_program, maximum_operations=4000000)
    assert odd_expansion.original_source_coefficient(tuple(range(odd_program.majorana_dimension))) == {
        (0, ()): adapter.model.gaussian(-1)}

    budget_checks = []
    original_recursion_limit = sys.getrecursionlimit()
    for limits in [{'maximum_operations': 10}, {'maximum_terms': 1}]:
        tested = adapter.WilsonPolynomialExpander(program, **limits)
        try:
            tested.expand_for_certificate()
        except adapter.ExpansionBudgetExceeded:
            budget_checks.append(limits)
        else:
            raise AssertionError('Incomplete coefficient input was returned')
        assert sys.getrecursionlimit() == original_recursion_limit
    try:
        expansion.engine_mass_integrand({(0, ()): adapter.model.IMAGINARY})
    except ArithmeticError:
        imaginary_refused = True
    else:
        raise AssertionError('Imaginary scalar coefficient silently accepted')

    return {
        'status': 'PASS',
        'reviewer': 'ChatGPT GPT-6 Astra Pro / quartic_full_space_review',
        'arithmetic': 'exact rational and Gaussian-rational arithmetic',
        'physical_period': 6,
        'physical_separation': 2,
        'original_sites': program.volume,
        'original_links': program.link_count,
        'original_majorana_coordinates': program.majorana_dimension,
        'independent_original_matrix_entry_checks': entry_checks,
        'independent_full_spinor_source_and_trace_reality_checks': row_checks,
        'near_saturated_complete_original_coefficients': coefficient_records,
        'singular_full_background_mass': '0',
        'singular_background_seam_links': 'U=-i sigma_1 on every temporal seam link; all other links one',
        'full_background_exact_kernel_witnesses': 8,
        'kernel_vector_row_checks': kernel_rows_checked,
        'vacuum_pfaffian_zero_by_full_operator_kernel': True,
        'original_full_saturation_at_singular_background': '1',
        'period9_full_saturation_orientation_only': '-1',
        'expansion_budget_failures_return_no_input': budget_checks,
        'global_recursion_limit_unchanged': True,
        'imaginary_scalar_coefficient_rejected': imaginary_refused,
        'complete_Wilson_Haar_integral_executed': False,
        'physical_Ward_root_certified': False,
    }


if __name__ == '__main__':
    receipt = run()
    receipt['reviewed_files'] = []
    for filename in ['wilson_ward_compiler.py', 'certificate_adapter.py', 'verify_physical_compiler.py']:
        content = (HERE / filename).read_bytes()
        receipt['reviewed_files'].append({'path': filename,
            'git_blob': sha1(b'blob ' + str(len(content)).encode() + b'\0' + content).hexdigest(),
            'sha256': sha256(content).hexdigest()})
    receipt['review_script_sha256'] = sha256(Path(__file__).read_bytes()).hexdigest()
    (HERE / 'compiler_independent_certificate.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps(receipt, indent=2, sort_keys=True))
