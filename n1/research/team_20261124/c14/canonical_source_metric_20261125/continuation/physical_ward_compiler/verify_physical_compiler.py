"""Exact complete-period N=6 Wilson compiler verification, not a root test."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib
import importlib.util
import json
import sys

HERE = Path(__file__).resolve().parent


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    sys.modules[name] = result
    spec.loader.exec_module(result)
    return result


w = module('physical_wilson_compiler', HERE / 'wilson_ward_compiler.py')
a = module('physical_wilson_certificate_adapter', HERE / 'certificate_adapter.py')
program = w.WilsonWardProgram(6, 2)
assert (program.volume, program.link_count, program.majorana_dimension) == (1296, 5184, 15552)
try:
    w.WilsonWardProgram(3, 1)
except ValueError:
    pass
else:
    raise AssertionError('The excluded period N=3 was accepted')

# Exact original Clifford frame, full four-spinor charge orientation and reality.
unit = w.identity(4)
for mu, gamma in enumerate(w.GAMMA):
    assert w.matrix_multiply(w.transpose(gamma), w.CHARGE) == w.scale(w.matrix_multiply(w.CHARGE, gamma), -1)
    for nu, other in enumerate(w.GAMMA):
        assert w.matrix_add(w.matrix_multiply(gamma, other), w.matrix_multiply(other, gamma)) == w.scale(unit, 2 * int(mu == nu))
assert w.transpose(w.CHARGE) == w.scale(w.CHARGE, -1)
assert w.matrix_multiply(w.CHARGE, w.CHARGE) == w.scale(unit, -1)
reality = w.matrix_multiply(w.GAMMA[1], w.GAMMA[3])
assert w.matrix_conjugate(reality) == reality
assert w.transpose(reality) == w.scale(reality, -1)
assert w.matrix_multiply(reality, reality) == w.scale(unit, -1)
assert w.matrix_multiply(reality, w.CHARGE) == w.matrix_multiply(w.CHARGE, reality)
for gamma in w.GAMMA:
    assert w.matrix_multiply(w.matrix_multiply(reality, w.matrix_conjugate(gamma)),
                             w.transpose(reality)) == gamma
for trace in w.TRACE_MATRICES:
    assert w.matrix_multiply(reality, trace) == w.matrix_multiply(trace, reality)
pf_charge = w.add(w.mul(w.CHARGE[0][1], w.CHARGE[2][3]),
                 w.add(w.neg(w.mul(w.CHARGE[0][2], w.CHARGE[1][3])),
                       w.mul(w.CHARGE[0][3], w.CHARGE[1][2])))
assert pf_charge == w.gaussian(-1)
assert (-1) ** (3 * program.volume) == 1

# All 5,184 actual links are nontrivial exact unit quaternions. Axes and signs
# vary over all four original coordinates. No gauge variable is removed from
# the compiler; these values are one complete noncommuting evaluation.
links = []
gauge = {}
for site in program.sites():
    axis = (2 * site[0] + site[1] + 2 * site[2] + site[3]) % 3
    point = [Q(1, 3), Q(0), Q(0), Q(0)]
    point[axis + 1] = Q(2, 3)
    point[(axis + 1) % 3 + 1] = Q(2, 3)
    gauge[site] = tuple(point)
    for direction in range(4):
        axis = (site[0] + 2 * site[1] + site[2] + 2 * site[3] + direction) % 3
        sign = (-1) ** (site[0] + site[1] + 2 * site[2] + direction)
        link = [Q(3, 5), Q(0), Q(0), Q(0)]
        link[axis + 1] = sign * Q(4, 5)
        links.append(tuple(link))
changed = []
for site in program.sites():
    for direction in range(4):
        endpoint = program.neighbor(site, direction)
        value = w.quaternion_multiply(w.quaternion_multiply(
            gauge[site], links[program.link_index(site, direction)]),
            w.quaternion_inverse(gauge[endpoint]))
        changed.append(value)
evaluation = w.GaugeEvaluation(program, links)
transformed = w.GaugeEvaluation(program, changed)

seams = 0
noncommuting_adjacent_pairs = 0
for site in program.sites():
    for direction in range(4):
        index = program.link_index(site, direction)
        endpoint = program.neighbor(site, direction)
        rotation = w.adjoint_rotation(links[index])
        transported = w.real_matrix_multiply(w.real_matrix_multiply(
            w.adjoint_rotation(gauge[site]), rotation),
            w.transpose(w.adjoint_rotation(gauge[endpoint])))
        assert transported == w.adjoint_rotation(changed[index])
        assert w.real_matrix_multiply(rotation, w.transpose(rotation)) == tuple(
            tuple(Q(int(i == j)) for j in range(3)) for i in range(3))
        seams += int(program.spinor_seam(site, direction) == -1)
        # The original forward and reverse spin factors give skew A=C D_W.
        forward = w.scale(w.matrix_multiply(w.CHARGE, w.matrix_add(
            unit, w.scale(w.GAMMA[direction], -1))), Q(-1, 2))
        backward = w.scale(w.matrix_multiply(w.CHARGE, w.matrix_add(
            unit, w.GAMMA[direction])), Q(-1, 2))
        assert backward == w.scale(w.transpose(forward), -1)
    for first, second in w.PLANES:
        left = links[program.link_index(site, first)]
        right = links[program.link_index(site, second)]
        noncommuting_adjacent_pairs += int(w.quaternion_multiply(left, right) != w.quaternion_multiply(right, left))
assert seams == 216

curvature_covariance_checks = 0
nonzero_clover_planes = 0
for site in program.sites():
    original = evaluation.curvature(site)
    moved = transformed.curvature(site)
    rotation = w.adjoint_rotation(gauge[site])
    for number, plane in enumerate(w.PLANES):
        expected = tuple(sum(rotation[i][j] * original[number][j] for j in range(3))
                         for i in range(3))
        assert moved[number] == expected
        curvature_covariance_checks += 1
        nonzero_clover_planes += int(any(original[number]))
assert curvature_covariance_checks == 7776
assert evaluation.gauge_energy() == transformed.gauge_energy()

# Independent 2x2 matrix multiplication checks the actual ordered words.
def fundamental(value):
    return ((w.gaussian((value[0], -value[3])), w.gaussian((-value[2], -value[1]))),
            (w.gaussian((value[2], -value[1])), w.gaussian((value[0], value[3]))))


for path, quaternion in evaluation.words.items():
    current = w.identity(2)
    for entry in path:
        value = links[abs(entry) - 1]
        if entry < 0:
            value = w.quaternion_inverse(value)
        current = w.matrix_multiply(current, fundamental(value))
    assert current == fundamental(quaternion)

# Compile all six exact exterior two-source coefficient tensors at the full
# noncommuting field. Both real and imaginary intermediate coefficients remain.
probe = evaluation.source_rows((0, 0, 0, 0), 'chi')
channel_hashes = {}
nonzero_source_coefficients = {}
imaginary_intermediate_coefficients = {}
source_tensor_count = 0
for name in ['c1', 'c2', 's1', 's2', 'tau1', 'tau2']:
    digest = hashlib.sha256()
    nonzero = imaginary = tensors = 0
    for site, coefficient, current, trace_number in program.source_terms(name):
        rows = evaluation.source_rows(site, current)
        source = w.scale(w.source_bilinear(rows, probe, trace_number), coefficient)
        tensors += 1
        for i in range(12):
            for j in range(12):
                value = source[i][j]
                first = 12 * program.site_index(site) + i
                second = j
                assert first != second
                digest.update(f'{first},{second}:{value[0]},{value[1]};'.encode())
                nonzero += int(value != w.ZERO)
                imaginary += int(value[1] != 0)
        # All spinor rows obey the exact S0=gamma0 chi-2 T0 identity.
        assert evaluation.source_rows(site, 'S0') == w.matrix_add(
            w.matrix_multiply(w.GAMMA[0], evaluation.source_rows(site, 'chi')),
            w.scale(evaluation.source_rows(site, 'T0'), -2))
    channel_hashes[name] = digest.hexdigest()
    nonzero_source_coefficients[name] = nonzero
    imaginary_intermediate_coefficients[name] = imaginary
    source_tensor_count += tensors
assert source_tensor_count == 2160

# Independent sparse multiplication by the COMPLETE original -D_W(0), with
# both directions, every spin/color block and the original temporal seam.
def tensor(color, spin):
    return tuple(tuple(w.mul(color[a][b], spin[alpha][beta])
                       for b in range(3) for beta in range(4))
                 for a in range(3) for alpha in range(4))


color_identity = tuple(tuple(Q(int(i == j)) for j in range(3)) for i in range(3))
zero_block = w.matrix([[0] * 12 for _ in range(12)])
propagators = [{(0, 0, 0, 0): tensor(color_identity, w.scale(w.CHARGE, -1))}]
for order in [1, 2]:
    output = {}
    for site, block in propagators[-1].items():
        output[site] = w.matrix_add(output.get(site, zero_block), w.scale(block, -4))
        for direction in range(4):
            tail = program.neighbor(site, direction, -1)
            forward = tensor(w.adjoint_rotation(links[program.link_index(tail, direction)]),
                             w.scale(w.matrix_add(unit, w.scale(w.GAMMA[direction], -1)),
                                     Q(program.spinor_seam(tail, direction), 2)))
            output[tail] = w.matrix_add(output.get(tail, zero_block),
                                        w.matrix_multiply(forward, block))
            head = program.neighbor(site, direction)
            backward = tensor(w.transpose(w.adjoint_rotation(links[program.link_index(site, direction)])),
                              w.scale(w.matrix_add(unit, w.GAMMA[direction]),
                                      Q(program.spinor_seam(site, direction), 2)))
            output[head] = w.matrix_add(output.get(head, zero_block),
                                        w.matrix_multiply(backward, block))
    propagators.append(output)
leading = {}
for name in channel_hashes:
    first_order = 2 if name.startswith('c') else 1
    values = []
    for order in range(first_order + 1):
        value = w.ZERO
        for site, coefficient, current, trace_number in program.source_terms(name):
            block = propagators[order].get(site)
            if block is None:
                continue
            source = w.source_bilinear(evaluation.source_rows(site, current), probe, trace_number)
            for i in range(12):
                for j in range(12):
                    value = w.add(value, w.mul(coefficient, w.mul(source[i][j], block[i][j])))
        values.append(value)
    assert all(value == w.ZERO for value in values[:-1])
    degree, formula = w.highest_mass_source_coefficient(program, evaluation, name)
    assert values[-1] == formula and formula[1] == 0 and formula[0] != 0
    leading[name] = {'mass_degree': degree, 'coefficient': str(formula[0]),
                     'independent_full_operator_power_agrees': True}

# The generic expansion interface must fail closed on a deliberate tiny budget.
source_oracle = a.WilsonPolynomialExpander(a.model.WilsonWardProgram(6, 2),
                                          maximum_operations=2000000)
all_indices = tuple(range(program.majorana_dimension))
assert source_oracle.original_source_coefficient(all_indices) == {(0, ()): w.ONE}
swapped = (1, 0) + all_indices[2:]
assert source_oracle.original_source_coefficient(swapped) == {(0, ()): w.gaussian(-1)}
assert source_oracle.original_source_coefficient(all_indices[:-1]) == {}
assert source_oracle.original_source_coefficient((0, 0)) == {}
try:
    a.WilsonPolynomialExpander(a.model.WilsonWardProgram(6, 2),
                               maximum_operations=10).expand_for_certificate()
except a.ExpansionBudgetExceeded:
    no_partial_input = True
else:
    raise AssertionError('Incomplete physical expansion was returned as a certificate input')

serialized = program.serialize()
(HERE / 'compiled_period6.json').write_text(json.dumps(serialized, separators=(',', ':')) + '\n')
certificate = {
    'status': 'PASS',
    'physical_lattice_period': 6, 'physical_time_separation': 2,
    'sites': 1296, 'original_SU2_links': 5184, 'real_quaternion_variables': 20736,
    'majorana_coordinates': 15552, 'full_skew_matrix_shape': [15552, 15552],
    'forward_plus_reverse_hops': 10368,
    'antiperiodic_forward_seam_links': seams,
    'gauge_action_plaquettes': 7776,
    'original_oriented_clover_words': 31104,
    'distinct_ordered_words_checked_by_2x2_matrices': len(evaluation.words),
    'all_clover_covariance_checks': curvature_covariance_checks,
    'nonzero_clover_planes_in_full_field': nonzero_clover_planes,
    'noncommuting_same_base_direction_pairs': noncommuting_adjacent_pairs,
    'exact_gauge_energy_S_W_over_4': str(evaluation.gauge_energy()),
    'gauge_transformed_energy_identical': True,
    'all_four_spinor_Clifford_and_reality_identities': True,
    'original_charge_Pfaffian_per_color': '-1',
    'full_charge_orientation': '1',
    'all_six_current_source_tensors': source_tensor_count,
    'all_source_tensor_entries_checked': source_tensor_count * 144,
    'nonzero_source_coefficients': nonzero_source_coefficients,
    'retained_imaginary_intermediate_coefficients': imaginary_intermediate_coefficients,
    'exact_source_tensor_sha256': channel_hashes,
    'actual_polynomial_leading_coefficients_at_declared_full_gauge_field': leading,
    'unconstrained_quaternion_scalar_reality': 'proved by full-spinor congruence, not numerical sampling',
    'certificate_adapter_budget_failure_returns_no_partial_input': no_partial_input,
    'pfaffian_backend': 'explicit work stack; long frame allocations charged before construction; no recursion-limit change',
    'actual_full_15552_generator_saturation_coefficient': '1',
    'full_saturation_single_swap_coefficient': '-1',
    'complete_original_source_oracle_includes_all_degrees': True,
    'compiled_circuit_sha256': w.canonical_json_hash(serialized),
    'physical_Wilson_source_circuit_compiled': True,
    'complete_expanded_haar_input_materialized': False,
    'physical_compact_integral_evaluated': False,
    'physical_mass_root_certified': False,
    'milestone_completion_points_claimed': 0,
}
(HERE / 'physical_compiler_certificate.json').write_text(json.dumps(certificate, indent=2) + '\n')
print(json.dumps(certificate, indent=2))
