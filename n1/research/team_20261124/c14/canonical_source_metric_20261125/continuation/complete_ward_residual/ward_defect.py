"""Complete original Wilson B0 and mass-mark circuits.

Author: ChatGPT, GPT-6 Astra Pro, coordinating agent /root.
Human operator: Li Botao.  All arithmetic is exact.  Evaluation is at a
complete original gauge configuration, with every Majorana coordinate kept.
No compact gauge integral or physical critical root is computed here.
"""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import importlib.util
import sys


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


w = _load('defect_full_wilson_input', Path(__file__).resolve().parent /
          'inputs' / 'wilson_ward_compiler.py')


def exterior_add(target, word, coefficient):
    """Accumulate an ordered word in the original full exterior algebra."""
    coefficient = w.gaussian(coefficient)
    if coefficient == w.ZERO or len(set(word)) != len(word):
        return
    inversions = sum(word[i] > word[j] for i in range(len(word))
                     for j in range(i + 1, len(word)))
    word = tuple(sorted(word))
    value = w.add(target.get(word, w.ZERO),
                  w.mul((-1) ** inversions, coefficient))
    if value == w.ZERO:
        target.pop(word, None)
    else:
        target[word] = value


def exterior_sum(*terms):
    result = {}
    for polynomial, factor in terms:
        for word, coefficient in polynomial.items():
            exterior_add(result, word, w.mul(factor, coefficient))
    return result


def exterior_product(left, right):
    result = {}
    for word1, coefficient1 in left.items():
        for word2, coefficient2 in right.items():
            exterior_add(result, word1 + word2, w.mul(coefficient1, coefficient2))
    return result


def adjoint_generator(color):
    basis = [Q(0), Q(0), Q(0), Q(0)]
    basis[color + 1] = Q(1, 2)
    result = []
    for other in range(3):
        unit = [Q(0), Q(0), Q(0), Q(0)]
        unit[other + 1] = Q(1)
        left = w.quaternion_multiply(basis, unit)
        right = w.quaternion_multiply(unit, basis)
        result.append(tuple(left[j] - right[j] for j in range(1, 4)))
    return tuple(zip(*result))


class FullDefect:
    def __init__(self, evaluation):
        self.evaluation = evaluation
        self.program = evaluation.program
        self.incident = [[] for _ in range(self.program.link_count)]
        for site in self.program.sites():
            for plane in w.PLANES:
                word = self.program.clover_paths(site, plane)[0]
                for entry in word:
                    self.incident[abs(entry) - 1].append(word)

    @lru_cache(None)
    def rotation(self, link):
        return w.adjoint_rotation(self.evaluation.links[link])

    def word_derivative(self, word, link, color):
        """Exact left Lie derivative, including every inverse occurrence."""
        tangent = [Q(0)] * 4
        tangent[color + 1] = Q(1, 2)
        answer = [Q(0)] * 4
        for position, entry in enumerate(word):
            if abs(entry) - 1 != link:
                continue
            value = (Q(1), Q(0), Q(0), Q(0))
            for cursor, other in enumerate(word):
                factor = self.evaluation.links[abs(other) - 1]
                if other < 0:
                    factor = w.quaternion_inverse(factor)
                if cursor == position:
                    factor = (w.quaternion_multiply(tangent, factor) if other > 0
                              else tuple(-x for x in w.quaternion_multiply(factor, tangent)))
                value = w.quaternion_multiply(value, factor)
            answer = [a + b for a, b in zip(answer, value)]
        return tuple(answer)

    @lru_cache(None)
    def link_force(self, link, color):
        return -4 * sum(self.word_derivative(word, link, color)[0]
                        for word in self.incident[link])

    @lru_cache(None)
    def endpoint_force(self, site, direction, color):
        previous = self.program.neighbor(site, direction, -1)
        incoming = self.program.link_index(previous, direction)
        return -Q(1, 2) * (
            self.link_force(self.program.link_index(site, direction), color)
            + sum(self.rotation(incoming)[other][color] * self.link_force(incoming, other)
                  for other in range(3)))

    @lru_cache(None)
    def dirac_rows(self, site, mass=Q(0)):
        """The full twelve Wilson rows at one site, with all nine sites."""
        rows = [{} for _ in range(12)]
        for color, spin in product(range(3), range(4)):
            exterior_add(rows[4 * color + spin],
                         (self.program.coordinate_index(site, color, spin),), mass + 4)
        for direction, sign in product(range(4), (1, -1)):
            neighbor = self.program.neighbor(site, direction, sign)
            tail = site if sign == 1 else neighbor
            rotation = self.rotation(self.program.link_index(tail, direction))
            if sign == -1:
                rotation = w.transpose(rotation)
            spin_matrix = w.matrix_add(w.identity(4), w.scale(w.GAMMA[direction], -sign))
            coefficient = Q(-self.program.spinor_seam(tail, direction), 2)
            for color, spin, other, beta in product(range(3), range(4), range(3), range(4)):
                exterior_add(rows[4 * color + spin],
                             (self.program.coordinate_index(neighbor, other, beta),),
                             w.mul(coefficient * rotation[color][other], spin_matrix[spin][beta]))
        return tuple(rows)

    @lru_cache(None)
    def current(self, site, name, direction=0):
        blocks = [w.matrix([[0] * 4 for _ in range(4)]) for _ in range(3)]
        for plane_number, plane in enumerate(w.PLANES):
            if name == 'chi':
                spin = w.CLIFFORD_PLANES[plane_number]
            elif name == 'S':
                spin = w.matrix_multiply(w.CLIFFORD_PLANES[plane_number], w.GAMMA[direction])
            elif name == 'T':
                if direction == plane[0]:
                    spin = w.GAMMA[plane[1]]
                elif direction == plane[1]:
                    spin = w.scale(w.GAMMA[plane[0]], -1)
                else:
                    continue
            else:
                raise ValueError('Unknown original current')
            for color in range(3):
                blocks[color] = w.matrix_add(blocks[color], w.scale(
                    spin, self.evaluation.curvature(site)[plane_number][color]))
        result = [{} for _ in range(4)]
        for alpha, color, spin in product(range(4), range(3), range(4)):
            exterior_add(result[alpha], (self.program.coordinate_index(site, color, spin),),
                         blocks[color][alpha][spin])
        return tuple(result)

    def current_difference(self, site, name, direction):
        plus = self.program.neighbor(site, direction)
        minus = self.program.neighbor(site, direction, -1)
        return tuple(exterior_sum((self.current(plus, name, direction)[alpha],
                              Q(self.program.spinor_seam(site, direction), 2)),
                             (self.current(minus, name, direction)[alpha],
                              Q(-self.program.spinor_seam(minus, direction), 2)))
                for alpha in range(4))

    @lru_cache(None)
    def differentiated_quadratic(self, link, color):
        """lambda^T C (X_link,color D_W) lambda; no one-half factor."""
        tail = self.program.site(link // 4)
        direction = link % 4
        head = self.program.neighbor(tail, direction)
        derivative = w.real_matrix_multiply(adjoint_generator(color), self.rotation(link))
        answer = {}
        for first, second, colors, sign in (
                (tail, head, derivative, -1),
                (head, tail, w.transpose(derivative), 1)):
            spin_matrix = w.matrix_multiply(w.CHARGE, w.matrix_add(
                w.identity(4), w.scale(w.GAMMA[direction], sign)))
            factor = Q(-self.program.spinor_seam(tail, direction), 2)
            for a, alpha, b, beta in product(range(3), range(4), range(3), range(4)):
                exterior_add(answer,
                             (self.program.coordinate_index(first, a, alpha),
                              self.program.coordinate_index(second, b, beta)),
                             w.mul(factor * colors[a][b], spin_matrix[alpha][beta]))
        return answer

    def b0(self, site):
        """Return (linear part, coefficient of g^2), all four spinors.

        The linear formula is exactly -div S - gamma E lambda + gamma(F)D_W(0)lambda,
        equal to -R+gamma(F)Wlambda by the original pointwise identity (10).
        """
        linear = [{} for _ in range(4)]
        cubic = [{} for _ in range(4)]
        for direction in range(4):
            difference = self.current_difference(site, 'S', direction)
            for alpha in range(4):
                linear[alpha] = exterior_sum((linear[alpha], 1), (difference[alpha], -1))
            previous = self.program.neighbor(site, direction, -1)
            outgoing = self.program.link_index(site, direction)
            incoming = self.program.link_index(previous, direction)
            for color in range(3):
                quadratic = exterior_sum((self.differentiated_quadratic(outgoing, color), 1), *[
                    (self.differentiated_quadratic(incoming, other), self.rotation(incoming)[other][color])
                    for other in range(3)])
                for alpha, spin in product(range(4), repeat=2):
                    gamma = w.GAMMA[direction][alpha][spin]
                    if gamma == w.ZERO:
                        continue
                    index = self.program.coordinate_index(site, color, spin)
                    exterior_add(linear[alpha], (index,),
                                 w.mul(-self.endpoint_force(site, direction, color), gamma))
                    for word, coefficient in quadratic.items():
                        exterior_add(cubic[alpha], (index,) + word,
                                     w.mul(Q(1, 4), w.mul(gamma, coefficient)))
        dirac = self.dirac_rows(site)
        curvature_rows = self.current(site, 'chi')
        for alpha in range(4):
            for (index,), coefficient in curvature_rows[alpha].items():
                for word, value in dirac[index % 12].items():
                    exterior_add(linear[alpha], word, w.mul(coefficient, value))
        return tuple(linear), tuple(cubic)

    def traced_probe(self, spinor, trace, probe=(0, 0, 0, 0)):
        result = {}
        for alpha, beta in product(range(4), repeat=2):
            factor = w.TRACE_MATRICES[trace][alpha][beta]
            if factor == w.ZERO:
                continue
            term = exterior_product(spinor[beta], self.current(probe, 'chi')[alpha])
            result = exterior_sum((result, 1), (term, factor))
        return result

    def mass_marks(self):
        """All 6V original local ordered mass pairs; contacts are not omitted."""
        for site in self.program.sites():
            for color, alpha, beta in product(range(3), range(4), range(4)):
                if alpha < beta and w.CHARGE[alpha][beta] != w.ZERO:
                    yield (self.program.coordinate_index(site, color, alpha),
                           self.program.coordinate_index(site, color, beta)), w.CHARGE[alpha][beta]

    def serialize(self):
        p = self.program
        sites = [(p.separation,) + spatial for spatial in product(range(p.period), repeat=3)]
        return {
            'format': 'complete-physical-Wilson-B0-mass-mark-circuit-v1',
            'period': p.period, 'separation': p.separation,
            'volume': p.volume, 'majorana_dimension': p.majorana_dimension,
            'spatial_sink_sites': [p.site_index(site) for site in sites],
            'original_probe': 'full chi(0), every electric and magnetic clover plane',
            'B0_linear': '-sum_mu partial_mu^c S_mu - sum_mu,a gamma_mu E_mu^a lambda^a + gamma(F^a)(D_W(0)lambda)^a',
            'B0_cubic': 'g^2/4 sum_mu,a gamma_mu lambda_x^a [lambda^T C (X_(x,mu),a D_W + sum_b Ad(U_(x-mu,mu)^-1)^(a,b) X_(x-mu,mu),b D_W) lambda]',
            'mass_marks': [[list(word), [str(value[0]), str(value[1])]] for word, value in self.mass_marks()],
            'source_product_order': 'B0_or_current, full_chi_probe, original_mass_pair',
            'two_and_four_source_degrees': [2, 4],
            'marked_source_degrees': [4, 6],
            'same_site_and_repeated_generator_contacts': 'exact exterior multiplication',
            'all_background_Pfaffian_kernel_strata': 'undivided complete complementary Pfaffians',
            'all_original_source_degrees_retained': True,
            'integrated_Ward_response_certified': False,
            'critical_mass_trajectory_certified': False,
        }
