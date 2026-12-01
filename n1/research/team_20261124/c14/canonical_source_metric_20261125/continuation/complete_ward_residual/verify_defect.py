"""Exact complete-field B0, gauge-force and marked-minor verification."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations, product
import hashlib
import importlib.util
import json
import sys

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('goal41_full_defect', HERE / 'ward_defect.py')
d = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = d
spec.loader.exec_module(d)
w = d.w
p = w.WilsonWardProgram(6, 2)

# One full noncommuting compact configuration, no fields removed.
links = []
for site in p.sites():
    for direction in range(4):
        axis = (site[0] + 2 * site[1] + site[2] + 2 * site[3] + direction) % 3
        sign = (-1) ** (site[0] + site[1] + 2 * site[2] + direction)
        link = [Q(3, 5), Q(0), Q(0), Q(0)]
        link[axis + 1] = sign * Q(4, 5)
        links.append(tuple(link))
e = w.GaugeEvaluation(p, links)
f = d.FullDefect(e)


def curvature(site, rho, sigma, color):
    if rho == sigma:
        return Q(0)
    plane = (min(rho, sigma), max(rho, sigma))
    return (1 if rho < sigma else -1) * e.curvature(site)[w.PLANES.index(plane)][color]


def transported_curvature(site, mu, sign, plane, color):
    neighbor = p.neighbor(site, mu, sign)
    tail = site if sign == 1 else neighbor
    rotation = f.rotation(p.link_index(tail, mu))
    if sign == -1:
        rotation = w.transpose(rotation)
    return sum(rotation[color][other] * curvature(neighbor, *plane, other)
               for other in range(3))


def shifted_field(site, mu, sign, color, spin):
    neighbor = p.neighbor(site, mu, sign)
    tail = site if sign == 1 else neighbor
    rotation = f.rotation(p.link_index(tail, mu))
    if sign == -1:
        rotation = w.transpose(rotation)
    answer = {}
    for other in range(3):
        d.exterior_add(answer, (p.coordinate_index(neighbor, other, spin),),
                       p.spinor_seam(tail, mu) * rotation[color][other])
    return answer


def original_linear_b0(site):
    """Independently evaluate -R_product-R_Bianchi-R_force+gamma(F)Wlambda."""
    result = [{} for _ in range(4)]
    for mu, color, plane_number in product(range(4), range(3), range(6)):
        rho, sigma = w.PLANES[plane_number]
        clifford = w.CLIFFORD_PLANES[plane_number]
        product_spin = w.matrix_multiply(clifford, w.GAMMA[mu])
        triple = w.matrix_add(product_spin, w.matrix_add(
            w.scale(w.GAMMA[rho], -int(sigma == mu)),
            w.scale(w.GAMMA[sigma], int(rho == mu))))
        for sign in (1, -1):
            transported = transported_curvature(site, mu, sign, (rho, sigma), color)
            delta = transported - curvature(site, rho, sigma, color)
            for alpha, spin in product(range(4), repeat=2):
                field = d.exterior_sum((shifted_field(site, mu, sign, color, spin), 1),
                                      ({(p.coordinate_index(site, color, spin),): w.ONE}, -1))
                for word, coefficient in field.items():
                    d.exterior_add(result[alpha], word,
                                   w.mul(Q(-sign, 2) * delta,
                                         w.mul(product_spin[alpha][spin], coefficient)))
                d.exterior_add(result[alpha], (p.coordinate_index(site, color, spin),),
                               w.mul(Q(-sign, 2) * transported, triple[alpha][spin]))
    for nu, color, alpha, spin in product(range(4), range(3), range(4), range(4)):
        divergence = sum(Q(sign, 2) * transported_curvature(site, mu, sign, (mu, nu), color)
                         for mu, sign in product(range(4), (1, -1)))
        d.exterior_add(result[alpha], (p.coordinate_index(site, color, spin),),
                       w.mul(divergence - f.endpoint_force(site, nu, color), w.GAMMA[nu][alpha][spin]))
    for alpha in range(4):
        for (index,), coefficient in f.current(site, 'chi')[alpha].items():
            color, spin = (index % 12) // 4, index % 4
            d.exterior_add(result[alpha], (index,), w.mul(4, coefficient))
            for mu, sign in product(range(4), (1, -1)):
                for word, value in shifted_field(site, mu, sign, color, spin).items():
                    d.exterior_add(result[alpha], word, w.mul(Q(-1, 2), w.mul(coefficient, value)))
    return tuple(result)


linear_checks = []
cubic_counts = []
probe_counts = []
for site in ((2, 0, 0, 0), (5, 1, 2, 3), (0, 2, 1, 4)):
    linear, cubic = f.b0(site)
    assert linear == original_linear_b0(site)
    linear_checks.append(sum(map(len, linear)))
    cubic_counts.append([len(word) for word in cubic])
    assert all(polynomial and all(len(word) == 3 for word in polynomial) for polynomial in cubic)
    for trace in range(2):
        quadratic = f.traced_probe(linear, trace)
        quartic = f.traced_probe(cubic, trace)
        assert all(len(word) == 2 for word in quadratic)
        assert all(len(word) == 4 for word in quartic)
        probe_counts.append([len(quadratic), len(quartic)])

# Independently differentiate the adjoint quaternion polynomial on all four
# directions, both seam choices, and every generator.  This includes both
# inverse occurrences, without a finite-difference approximation.
rotation_checks = 0
for site in ((2, 0, 0, 0), (5, 0, 0, 0)):
    for mu, color in product(range(4), range(3)):
        link = p.link_index(site, mu)
        quaternion = e.links[link]
        tangent = [Q(0)] * 4
        tangent[color + 1] = Q(1, 2)
        derivative = w.quaternion_multiply(tangent, quaternion)
        inverse = w.quaternion_inverse(quaternion)
        inverse_derivative = tuple(-x for x in w.quaternion_multiply(inverse, tangent))
        columns = []
        for other in range(3):
            basis = [Q(0)] * 4
            basis[other + 1] = Q(1)
            left = w.quaternion_multiply(w.quaternion_multiply(derivative, basis), inverse)
            right = w.quaternion_multiply(w.quaternion_multiply(quaternion, basis), inverse_derivative)
            columns.append(tuple(left[j] + right[j] for j in range(1, 4)))
        assert tuple(zip(*columns)) == w.real_matrix_multiply(d.adjoint_generator(color), f.rotation(link))
        rotation_checks += 9

# Full original source coefficient, computed by its tiny complementary
# Pfaffian only because almost every original source is inserted.  This is
# not a change of the field integration space.
def polynomial_add(left, right, factor=1):
    result = dict(left)
    for power, coefficient in right.items():
        result[power] = w.add(result.get(power, w.ZERO), w.mul(factor, coefficient))
        if result[power] == w.ZERO:
            result.pop(power)
    return result


def polynomial_multiply(left, right):
    result = {}
    for a, ca in left.items():
        for b, cb in right.items():
            result = polynomial_add(result, {a + b: w.mul(ca, cb)})
    return result


def matrix_polynomial(first, second):
    site = p.coordinate_site(first)
    color, spin = (first % 12) // 4, first % 4
    answer = w.ZERO
    for beta in range(4):
        answer = w.add(answer, w.mul(w.CHARGE[spin][beta],
                                    f.dirac_rows(site)[4 * color + beta].get((second,), w.ZERO)))
    result = {} if answer == w.ZERO else {0: answer}
    if p.coordinate_site(second) == site and (second % 12) // 4 == color:
        mass_coefficient = w.CHARGE[spin][second % 4]
        if mass_coefficient != w.ZERO:
            result[1] = mass_coefficient
    return result


def pfaffian(active):
    if not active:
        return {0: w.ONE}
    result = {}
    for position in range(1, len(active)):
        rest = active[1:position] + active[position + 1:]
        result = polynomial_add(result, polynomial_multiply(
            matrix_polynomial(active[0], active[position]), pfaffian(rest)), (-1) ** (position + 1))
    return result


def original_coefficient(omitted, tail=()):
    # Selected external sources are every original index outside omitted, in
    # increasing order, followed by the explicitly ordered tail.
    omitted = set(omitted)
    if len(set(tail)) != len(tail) or any(index not in omitted for index in tail):
        return {}
    if (p.majorana_dimension - len(omitted) + len(tail)) % 2:
        return {}
    active = tuple(sorted(omitted.difference(tail)))
    inversions = sum(p.majorana_dimension - 1 - index - sum(other > index for other in omitted)
                     for index in tail)
    inversions += sum(tail[a] > tail[b] for a in range(len(tail)) for b in range(a + 1, len(tail)))
    selected_sum = p.majorana_dimension * (p.majorana_dimension - 1) // 2 - sum(omitted) + sum(tail)
    return polynomial_add({}, pfaffian(active), (-1) ** (inversions + selected_sum + 3 * p.volume))


marks = list(f.mass_marks())
assert len(marks) == 6 * p.volume == 7776
pool = tuple(p.coordinate_index((2, 0, 0, 0), color, spin) for color in range(3) for spin in range(4))
checks = 0
contact_zeros = 0
for length in (0, 2, 4, 6, 8, 10, 12):
    # One prefix per degree, plus all two-coordinate omissions.  Every check
    # still concerns the full 15,552-generator physical integral.
    omissions = [pool[:length]] if length != 2 else list(combinations(pool, 2))
    for omitted in omissions:
        coefficient = original_coefficient(omitted)
        derivative = {degree - 1: w.mul(degree, value) for degree, value in coefficient.items() if degree}
        marked = {}
        for word, value in marks:
            if any(index not in omitted for index in word):
                contact_zeros += 1
            marked = polynomial_add(marked, original_coefficient(omitted, word), value)
        assert derivative == polynomial_add({}, marked, -1)
        checks += 1
assert original_coefficient(()) == {0: w.ONE}
assert original_coefficient(pool[:2], (pool[0], pool[0])) == {}

compiled = f.serialize()
(HERE / 'compiled_period6_residual.json').write_text(json.dumps(compiled, indent=2) + '\n')
certificate = {
    'author': 'ChatGPT, GPT-6 Astra Pro, coordinating agent /root',
    'human_operator': 'Li Botao',
    'period': 6, 'separation': 2, 'volume': p.volume,
    'full_majorana_dimension': p.majorana_dimension,
    'all_original_links': p.link_count,
    'evaluated_linear_B0_coefficient_counts': linear_checks,
    'evaluated_cubic_B0_coefficient_counts_each_spinor': cubic_counts,
    'evaluated_traced_B0_probe_coefficient_counts': probe_counts,
    'independent_adjoint_Lie_derivative_entry_checks': rotation_checks,
    'original_mass_pairs': len(marks),
    'complete_source_mass_derivative_identities': checks,
    'explicit_repeated_source_mass_contact_zeros': contact_zeros,
    'full_saturation_coefficient': '1',
    'cubic_defect_nonzero_on_full_noncommuting_configuration': True,
    'compiled_sha256': hashlib.sha256((HERE / 'compiled_period6_residual.json').read_bytes()).hexdigest(),
    'compact_gauge_integral_executed': False,
    'physical_Ward_relative_bound_or_critical_root_proved': False,
}
(HERE / 'defect_certificate.json').write_text(json.dumps(certificate, indent=2) + '\n')
print(json.dumps(certificate, indent=2))
