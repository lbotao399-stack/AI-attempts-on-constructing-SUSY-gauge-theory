"""Executable exact expansion from the physical circuit to the Ward engine.

No term, coordinate or field is omitted. Exceeding an explicit work budget
raises ExpansionBudgetExceeded; no partially expanded input is returned.
Complete expansion at N=6 has not been executed and is not advertised as
practical. The algebra uses Q(i) until a whole scalar channel is collected.
"""
from __future__ import annotations
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path
import importlib.util
import sys

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('full_wilson_ward_compiler',
                                            HERE / 'wilson_ward_compiler.py')
model = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = model
spec.loader.exec_module(model)


class ExpansionBudgetExceeded(RuntimeError):
    pass


class ExactPolynomialRing:
    """Monomial (mass degree, sorted repeated quaternion-variable labels)."""
    def __init__(self, maximum_operations=100000, maximum_terms=100000):
        self.maximum_operations = maximum_operations
        self.maximum_terms = maximum_terms
        self.operations = 0

    def charge(self, count=1):
        self.operations += count
        if self.maximum_operations is not None and self.operations > self.maximum_operations:
            raise ExpansionBudgetExceeded('Exact expansion exceeded its operation budget; no input returned')

    def check_terms(self, polynomial):
        if self.maximum_terms is not None and len(polynomial) > self.maximum_terms:
            raise ExpansionBudgetExceeded('Exact expansion exceeded its term budget; no input returned')
        return polynomial

    @staticmethod
    def constant(value):
        value = model.gaussian(value)
        return {} if value == model.ZERO else {(0, ()): value}

    @staticmethod
    def mass():
        return {(1, ()): model.ONE}

    @staticmethod
    def variable(index):
        return {(0, (index,)): model.ONE}

    def add(self, left, right):
        result = dict(left)
        for key, value in right.items():
            self.charge()
            total = model.add(result.get(key, model.ZERO), value)
            if total == model.ZERO:
                result.pop(key, None)
            else:
                result[key] = total
            self.check_terms(result)
        return result

    def scale(self, polynomial, coefficient):
        coefficient = model.gaussian(coefficient)
        if coefficient == model.ZERO:
            return {}
        answer = {}
        for key, value in polynomial.items():
            self.charge()
            answer[key] = model.mul(value, coefficient)
        return answer

    def multiply(self, left, right):
        result = {}
        for (mass1, powers1), value1 in left.items():
            for (mass2, powers2), value2 in right.items():
                self.charge()
                key = mass1 + mass2, tuple(sorted(powers1 + powers2))
                total = model.add(result.get(key, model.ZERO), model.mul(value1, value2))
                if total == model.ZERO:
                    result.pop(key, None)
                else:
                    result[key] = total
                self.check_terms(result)
        return result

    def quaternion_multiply(self, left, right):
        products = [[self.multiply(a, b) for b in right] for a in left]
        rows = [((0, 0, 1), (1, 1, -1), (2, 2, -1), (3, 3, -1)),
                ((0, 1, 1), (1, 0, 1), (2, 3, 1), (3, 2, -1)),
                ((0, 2, 1), (2, 0, 1), (3, 1, 1), (1, 3, -1)),
                ((0, 3, 1), (3, 0, 1), (1, 2, 1), (2, 1, -1))]
        result = []
        for row in rows:
            total = {}
            for i, j, sign in row:
                total = self.add(total, self.scale(products[i][j], sign))
            result.append(total)
        return tuple(result)


class WilsonPolynomialExpander:
    def __init__(self, program, maximum_operations=100000, maximum_terms=100000):
        self.program = program
        self.ring = ExactPolynomialRing(maximum_operations, maximum_terms)
        self.current_polynomials = {}
        self.pfaffian_values = {(): self.ring.constant(1)}

    @lru_cache(None)
    def link(self, index, inverse=False):
        return tuple(self.ring.scale(self.ring.variable(4 * index + coordinate),
                                     -1 if inverse and coordinate else 1)
                     for coordinate in range(4))

    @lru_cache(None)
    def word(self, path):
        result = (self.ring.constant(1), {}, {}, {})
        for entry in path:
            result = self.ring.quaternion_multiply(
                result, self.link(abs(entry) - 1, entry < 0))
        return result

    @lru_cache(None)
    def rotation(self, link_index):
        columns = []
        for color in range(3):
            basis = tuple(self.ring.constant(int(i == color + 1)) for i in range(4))
            columns.append(self.ring.quaternion_multiply(
                self.ring.quaternion_multiply(self.link(link_index), basis),
                self.link(link_index, True))[1:])
        return tuple(zip(*columns))

    @lru_cache(None)
    def curvature(self, site, plane_number, color):
        answer = {}
        for path in self.program.clover_paths(site, model.PLANES[plane_number]):
            answer = self.ring.add(answer, self.word(path)[color + 1])
        return self.ring.scale(answer, Q(1, 2))

    @lru_cache(None)
    def source_row(self, site, current, output_spinor, color, input_spinor):
        answer = {}
        for plane_number, plane in enumerate(model.PLANES):
            if current == 'chi':
                spin = model.CLIFFORD_PLANES[plane_number]
            elif current == 'S0':
                spin = model.matrix_multiply(model.CLIFFORD_PLANES[plane_number], model.GAMMA[0])
            elif current == 'T0':
                if plane[0] != 0:
                    continue
                spin = model.GAMMA[plane[1]]
            else:
                raise ValueError('Unknown current')
            coefficient = spin[output_spinor][input_spinor]
            if coefficient != model.ZERO:
                answer = self.ring.add(answer, self.ring.scale(
                    self.curvature(site, plane_number, color), coefficient))
        return answer

    @lru_cache(None)
    def matrix_entry(self, first, second):
        """Full A=C D_W polynomial entry, in the declared original coordinates."""
        self.ring.charge()
        if first == second:
            return {}
        if first > second:
            return self.ring.scale(self.matrix_entry(second, first), -1)
        site1, site2 = self.program.coordinate_site(first), self.program.coordinate_site(second)
        color1, spin1 = (first % 12) // 4, first % 4
        color2, spin2 = (second % 12) // 4, second % 4
        if site1 == site2:
            if color1 != color2:
                return {}
            return self.ring.scale(self.ring.add(self.ring.mass(), self.ring.constant(4)),
                                   model.CHARGE[spin1][spin2])
        for direction in range(4):
            if site2 == self.program.neighbor(site1, direction):
                spin = model.matrix_multiply(model.CHARGE, model.matrix_add(
                    model.identity(4), model.scale(model.GAMMA[direction], -1)))
                factor = model.mul(Q(-self.program.spinor_seam(site1, direction), 2),
                                   spin[spin1][spin2])
                if factor == model.ZERO:
                    return {}
                return self.ring.scale(self.rotation(self.program.link_index(site1, direction))[color1][color2], factor)
            if site2 == self.program.neighbor(site1, direction, -1):
                spin = model.matrix_multiply(model.CHARGE, model.matrix_add(
                    model.identity(4), model.GAMMA[direction]))
                factor = model.mul(Q(-self.program.spinor_seam(site2, direction), 2),
                                   spin[spin1][spin2])
                if factor == model.ZERO:
                    return {}
                return self.ring.scale(self.rotation(self.program.link_index(site2, direction))[color2][color1], factor)
        return {}

    def neighbor_coordinates(self, first):
        site = self.program.coordinate_site(first)
        sites = {site}
        for direction in range(4):
            sites.add(self.program.neighbor(site, direction))
            sites.add(self.program.neighbor(site, direction, -1))
        return sorted(self.program.coordinate_index(point, color, spin)
                      for point in sites for color in range(3) for spin in range(4))

    def pfaffian(self, active):
        """Exact first-row expansion on an explicit work stack.

        Frame indexing, tuple creation and tuple-key work are charged before
        allocating the associated long objects. Python's recursion limit is
        never changed, even on the complete 15,552-coordinate matrix.
        """
        self.ring.charge(len(active) + 1)
        if len(active) % 2:
            return {}
        if active in self.pfaffian_values:
            return self.pfaffian_values[active]

        def frame(indices):
            self.ring.charge(6 * len(indices) + 108)
            positions = {value: index for index, value in enumerate(indices)}
            candidates = [(second, positions[second])
                          for second in self.neighbor_coordinates(indices[0])
                          if second in positions and positions[second] != 0]
            return {'indices': indices, 'candidates': candidates, 'cursor': 0,
                    'answer': {}, 'pending': None}

        stack = [frame(active)]
        while stack:
            current = stack[-1]
            if current['pending'] is not None:
                rest, entry, sign = current['pending']
                self.ring.charge(len(rest) + 1)
                term = self.ring.multiply(entry, self.pfaffian_values[rest])
                current['answer'] = self.ring.add(current['answer'],
                                                   self.ring.scale(term, sign))
                current['pending'] = None
                continue
            if current['cursor'] == len(current['candidates']):
                self.ring.charge(len(current['indices']) + 1)
                self.pfaffian_values[current['indices']] = current['answer']
                stack.pop()
                continue
            second, position = current['candidates'][current['cursor']]
            current['cursor'] += 1
            indices = current['indices']
            entry = self.matrix_entry(indices[0], second)
            if not entry:
                continue
            self.ring.charge(4 * len(indices) + 1)
            rest = indices[1:position] + indices[position + 1:]
            sign = (-1) ** (position + 1)
            if rest in self.pfaffian_values:
                term = self.ring.multiply(entry, self.pfaffian_values[rest])
                current['answer'] = self.ring.add(current['answer'],
                                                   self.ring.scale(term, sign))
            else:
                current['pending'] = (rest, entry, sign)
                stack.append(frame(rest))
        return self.pfaffian_values[active]

    def original_source_coefficient(self, ordered_indices):
        """Complete original exterior-source coefficient of any degree.

        The tuple gives the exact insertion order. Odd degrees and repeated
        generators vanish; every even degree through full saturation uses the
        same complementary Pfaffian, with no background inverse.
        """
        collected = []
        for index in ordered_indices:
            self.ring.charge()
            collected.append(index)
        ordered_indices = tuple(collected)
        if any(index < 0 or index >= self.program.majorana_dimension
               for index in ordered_indices):
            raise ValueError('Original source coordinate outside the full lattice')
        if len(ordered_indices) % 2 or len(set(ordered_indices)) != len(ordered_indices):
            return {}
        self.ring.charge(len(ordered_indices) * (len(ordered_indices).bit_length() + 4))
        rank = {index: position for position, index in enumerate(sorted(ordered_indices))}
        permutation = [rank[index] for index in ordered_indices]
        visited = set()
        cycles = 0
        for position in range(len(permutation)):
            if position in visited:
                continue
            cycles += 1
            while position not in visited:
                visited.add(position)
                position = permutation[position]
        parity = (len(permutation) - cycles + sum(ordered_indices)) % 2
        selected = set(ordered_indices)
        self.ring.charge(self.program.majorana_dimension)
        active = tuple(index for index in range(self.program.majorana_dimension)
                       if index not in selected)
        orientation = (-1) ** (3 * self.program.volume)
        return self.ring.scale(self.pfaffian(active), (-1) ** parity * orientation)

    def source_minor(self, first, second):
        return self.original_source_coefficient((first, second))

    def channel(self, name):
        """Expand the whole scalar channel before imposing its proven reality."""
        answer = {}
        origin = (0, 0, 0, 0)
        for site, difference_factor, current, trace_number in self.program.source_terms(name):
            trace = model.TRACE_MATRICES[trace_number]
            for color1, spin1, color2, spin2 in product(range(3), range(4), range(3), range(4)):
                coefficient = {}
                for alpha, beta in product(range(4), repeat=2):
                    if trace[alpha][beta] == model.ZERO:
                        continue
                    left = self.source_row(site, current, beta, color1, spin1)
                    right = self.source_row(origin, 'chi', alpha, color2, spin2)
                    term = self.ring.multiply(left, right)
                    coefficient = self.ring.add(coefficient, self.ring.scale(
                        term, model.mul(difference_factor, trace[alpha][beta])))
                if coefficient:
                    first = self.program.coordinate_index(site, color1, spin1)
                    second = self.program.coordinate_index(origin, color2, spin2)
                    answer = self.ring.add(answer, self.ring.multiply(
                        coefficient, self.source_minor(first, second)))
        return answer

    def engine_mass_integrand(self, polynomial):
        result = {}
        for (mass_degree, variables), coefficient in polynomial.items():
            if coefficient[1] != 0:
                raise ArithmeticError('Whole scalar channel has a nonzero imaginary coefficient')
            exponents = [0] * (4 * self.program.link_count)
            for variable in variables:
                exponents[variable] += 1
            result.setdefault(mass_degree, {})[tuple(exponents)] = coefficient[0]
        return result

    def gauge_energy(self):
        answer = {}
        for site in self.program.sites():
            for plane in model.PLANES:
                plaquette = self.word(self.program.clover_paths(site, plane)[0])[0]
                answer = self.ring.add(answer, self.ring.add(
                    self.ring.constant(1), self.ring.scale(plaquette, -1)))
        return answer

    def expand_for_certificate(self):
        channels = {name: self.engine_mass_integrand(self.channel(name))
                    for name in ['s1', 's2', 'tau1', 'tau2', 'c1', 'c2']}
        energy = self.engine_mass_integrand(self.gauge_energy())
        assert set(energy) <= {0}
        return {
            'complete': True,
            'amplitude_integrands': channels,
            'gauge_energy': energy.get(0, {}),
            'upper_energy': Q(12 * self.program.volume),
            'quaternion_dimensions': 4 * self.program.link_count,
            'arithmetic': 'exact real rational scalar coefficients after full Q(i) collection',
        }


def integrate_complete_input(complete_input, certificate_engine, beta_center, order):
    """Exact executable bridge to the previously published certificate engine.

    No physical N=6 call to this function is claimed. It accepts only a fully
    returned six-channel expansion and retains the engine's rigorous remainder.
    """
    if complete_input.get('complete') is not True:
        raise ValueError('A completed physical polynomial expansion is required')
    integrands = complete_input['amplitude_integrands']
    if set(integrands) != {'s1', 's2', 'tau1', 'tau2', 'c1', 'c2'}:
        raise ValueError('All six original Ward channels are required')
    upper = complete_input['upper_energy']
    tail = certificate_engine.exponential_tail(Q(beta_center) * upper, order)
    weight = certificate_engine.shifted_weight(
        complete_input['gauge_energy'], upper, beta_center, order)
    return {
        'amplitudes': {name: certificate_engine.integrate_mass_polynomial(
            integrand, weight, tail) for name, integrand in integrands.items()},
        'exponential_bound': certificate_engine.exponential_upper(Q(beta_center) * upper, order),
        'upper_energy': upper,
        'uniform_exponential_tail': tail,
    }
