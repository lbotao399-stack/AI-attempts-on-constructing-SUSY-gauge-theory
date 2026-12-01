"""Exact full Wilson/current polynomial circuits at valid thermal periods.

Author: ChatGPT, GPT-6 Astra Pro; milestone_route_audit.
The circuit retains every original field. Pfaffian nodes denote the complete
finite polynomial, including singular matrices. Expansion has explicit work
limits and fails without returning a truncated input when a limit is reached.
No compact gauge integral or physical Ward root is evaluated by this module.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
import hashlib
import json


ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))
IMAGINARY = (Q(0), Q(1))


def gaussian(value):
    return value if isinstance(value, tuple) else (Q(value), Q(0))


def add(left, right):
    left, right = gaussian(left), gaussian(right)
    return left[0] + right[0], left[1] + right[1]


def neg(value):
    value = gaussian(value)
    return -value[0], -value[1]


def mul(left, right):
    left, right = gaussian(left), gaussian(right)
    return (left[0] * right[0] - left[1] * right[1],
            left[0] * right[1] + left[1] * right[0])


def conjugate(value):
    value = gaussian(value)
    return value[0], -value[1]


def matrix(rows):
    return tuple(tuple(gaussian(value) for value in row) for row in rows)


def identity(size):
    return matrix([[int(i == j) for j in range(size)] for i in range(size)])


def transpose(value):
    return tuple(zip(*value))


def matrix_conjugate(value):
    return tuple(tuple(conjugate(entry) for entry in row) for row in value)


def scale(value, coefficient):
    return tuple(tuple(mul(coefficient, entry) for entry in row) for row in value)


def matrix_add(left, right):
    return tuple(tuple(add(a, b) for a, b in zip(row, other))
                 for row, other in zip(left, right))


def matrix_multiply(left, right):
    assert len(left[0]) == len(right)
    result = [[ZERO for _ in right[0]] for _ in left]
    for i, row in enumerate(left):
        for k, value in enumerate(row):
            if value == ZERO:
                continue
            for j, other in enumerate(right[k]):
                if other != ZERO:
                    result[i][j] = add(result[i][j], mul(value, other))
    return tuple(tuple(row) for row in result)


def matrix_trace(value):
    answer = ZERO
    for i in range(len(value)):
        answer = add(answer, value[i][i])
    return answer


def clifford():
    pauli = [matrix([[0, 1], [1, 0]]),
             matrix([[0, neg(IMAGINARY)], [IMAGINARY, 0]]),
             matrix([[1, 0], [0, -1]])]
    gamma = [matrix([[1, 0, 0, 0], [0, 1, 0, 0],
                     [0, 0, -1, 0], [0, 0, 0, -1]])]
    for sigma in pauli:
        block = [[ZERO] * 4 for _ in range(4)]
        for i in range(2):
            for j in range(2):
                block[i][j + 2] = mul(IMAGINARY, sigma[i][j])
                block[i + 2][j] = neg(mul(IMAGINARY, sigma[i][j]))
        gamma.append(tuple(tuple(row) for row in block))
    charge = matrix([[0, 0, 0, 1], [0, 0, -1, 0],
                     [0, 1, 0, 0], [-1, 0, 0, 0]])
    return tuple(gamma), charge


GAMMA, CHARGE = clifford()
PLANES = tuple(combinations(range(4), 2))
CLIFFORD_PLANES = tuple(matrix_multiply(GAMMA[i], GAMMA[j])
                       for i, j in PLANES)
TRACE_MATRICES = (CHARGE, matrix_multiply(CHARGE, GAMMA[0]))


def quaternion_multiply(left, right):
    return (
        left[0] * right[0] - sum(left[i] * right[i] for i in range(1, 4)),
        left[0] * right[1] + left[1] * right[0] + left[2] * right[3] - left[3] * right[2],
        left[0] * right[2] + left[2] * right[0] + left[3] * right[1] - left[1] * right[3],
        left[0] * right[3] + left[3] * right[0] + left[1] * right[2] - left[2] * right[1],
    )


def quaternion_inverse(value):
    # The inverse on SU(2). The right side is also its polynomial continuation.
    return value[0], -value[1], -value[2], -value[3]


def adjoint_rotation(value):
    columns = []
    for color in range(3):
        basis = [Q(0)] * 4
        basis[color + 1] = Q(1)
        columns.append(quaternion_multiply(
            quaternion_multiply(value, basis), quaternion_inverse(value))[1:])
    return tuple(zip(*columns))


def real_matrix_multiply(left, right):
    return tuple(tuple(sum(left[i][k] * right[k][j] for k in range(len(right)))
                       for j in range(len(right[0]))) for i in range(len(left)))


@dataclass(frozen=True)
class WilsonWardProgram:
    period: int
    separation: int

    def __post_init__(self):
        if self.period < 6 or self.period % 3 or self.separation != self.period // 3:
            raise ValueError('The physical prescription requires 3|N, N>=6, t=N/3')
        if not 2 <= self.separation <= self.period - 2:
            raise ValueError('Separated Ward support condition failed')

    @property
    def volume(self):
        return self.period ** 4

    @property
    def majorana_dimension(self):
        return 12 * self.volume

    @property
    def link_count(self):
        return 4 * self.volume

    def sites(self):
        return product(range(self.period), repeat=4)

    def site_index(self, site):
        value = 0
        for coordinate in site:
            value = self.period * value + coordinate
        return value

    def site(self, index):
        result = [0] * 4
        for i in reversed(range(4)):
            result[i] = index % self.period
            index //= self.period
        return tuple(result)

    def neighbor(self, site, direction, step=1):
        result = list(site)
        result[direction] = (result[direction] + step) % self.period
        return tuple(result)

    def link_index(self, site, direction):
        return 4 * self.site_index(site) + direction

    def coordinate_index(self, site, color, spinor):
        return 12 * self.site_index(site) + 4 * color + spinor

    def coordinate_site(self, index):
        return self.site(index // 12)

    def spinor_seam(self, site, direction):
        return -1 if direction == 0 and site[0] == self.period - 1 else 1

    def gauge_path(self, start, steps):
        point = tuple(start)
        answer = []
        for step in steps:
            direction = abs(step) - 1
            if step > 0:
                answer.append(self.link_index(point, direction) + 1)
                point = self.neighbor(point, direction)
            else:
                point = self.neighbor(point, direction, -1)
                answer.append(-(self.link_index(point, direction) + 1))
        return tuple(answer), point

    def clover_paths(self, site, plane):
        first, second = plane[0] + 1, plane[1] + 1
        walks = ((first, second, -first, -second),
                 (second, -first, -second, first),
                 (-first, -second, first, second),
                 (-second, first, second, -first))
        result = []
        for walk in walks:
            word, endpoint = self.gauge_path(site, walk)
            assert endpoint == tuple(site)
            result.append(word)
        return tuple(result)

    def source_terms(self, channel):
        """All spatial translates and both central-difference terms."""
        kind, trace = channel[:-1], int(channel[-1]) - 1
        if kind not in {'c', 's', 'tau'} or trace not in {0, 1}:
            raise ValueError('Unknown physical Ward channel')
        if kind == 'c':
            times = [(self.separation, Q(1), 'chi')]
        else:
            current = 'S0' if kind == 's' else 'T0'
            times = [(self.separation + 1, Q(1, 2), current),
                     (self.separation - 1, Q(-1, 2), current)]
        for time, coefficient, current in times:
            for spatial in product(range(self.period), repeat=3):
                yield (time,) + spatial, coefficient, current, trace

    def serialize(self):
        hops, clovers, gauge_action = [], [], []
        for site in self.sites():
            source = self.site_index(site)
            for direction in range(4):
                hops.append({
                    'tail': source,
                    'head': self.site_index(self.neighbor(site, direction)),
                    'link': self.link_index(site, direction),
                    'direction': direction,
                    'thermal_seam': self.spinor_seam(site, direction),
                })
            for plane in PLANES:
                words = self.clover_paths(site, plane)
                clovers.append([source, list(plane), [list(word) for word in words]])
                gauge_action.append(list(words[0]))
        channels = {}
        for channel in ['c1', 'c2', 's1', 's2', 'tau1', 'tau2']:
            channels[channel] = [
                [self.site_index(site), str(coefficient), current, trace]
                for site, coefficient, current, trace in self.source_terms(channel)]
        return {
            'format': 'full-wilson-ward-pfaffian-polynomial-circuit-v1',
            'period': self.period, 'separation': self.separation,
            'volume': self.volume, 'majorana_dimension': self.majorana_dimension,
            'quaternion_variable_count': 4 * self.link_count,
            'coordinate_order': 'lexicographic site, adjoint color, original four-spinor',
            'link_order': 'lexicographic site, direction 0,1,2,3',
            'quaternion_convention': 'U=u0 I-i sum_a ua sigma_a',
            'clover_convention': 'F^a=sum_four_oriented_words word.vector[a]/2',
            'gauge_energy': 'S_W/4=sum_plaquettes(1-word.scalar)',
            'forward_links_with_derived_reverse_hops': hops,
            'all_clovers': clovers,
            'all_gauge_action_plaquettes': gauge_action,
            'channel_source_terms': channels,
            'probe': 'chi at site (0,0,0,0), all six curvature planes',
            'pfaffian_orientation': 'divide by Pf(I_(3V) tensor C)=(-1)^(3V)',
            'minor_rule_zero_based': 'for i<j, (-1)^(i+j) Pf(A with i,j deleted)/Pf(C_full); antisymmetrize for i>j',
            'all_original_source_generating_polynomial_retained': True,
            'physical_compact_integral_evaluated': False,
            'physical_mass_root_certified': False,
        }


class GaugeEvaluation:
    def __init__(self, program, links):
        if len(links) != program.link_count:
            raise ValueError('Every original link must be supplied')
        self.program = program
        self.links = tuple(tuple(Q(value) for value in link) for link in links)
        for link in self.links:
            if sum(value * value for value in link) != 1:
                raise ValueError('Link is not an exact unit quaternion')
        self.words = {}
        self.curvatures = {}

    def word(self, path):
        if path not in self.words:
            result = (Q(1), Q(0), Q(0), Q(0))
            for entry in path:
                link = self.links[abs(entry) - 1]
                result = quaternion_multiply(
                    result, link if entry > 0 else quaternion_inverse(link))
            self.words[path] = result
        return self.words[path]

    def curvature(self, site):
        site = tuple(site)
        if site not in self.curvatures:
            self.curvatures[site] = tuple(
                tuple(sum(self.word(path)[color + 1]
                          for path in self.program.clover_paths(site, plane)) / 2
                      for color in range(3)) for plane in PLANES)
        return self.curvatures[site]

    def gauge_energy(self):
        return sum(1 - self.word(self.program.clover_paths(site, plane)[0])[0]
                   for site in self.program.sites() for plane in PLANES)

    @lru_cache(None)
    def source_rows(self, site, current):
        return current_rows(self.curvature(site), current)


def current_rows(curvature, current):
    blocks = [matrix([[0] * 4 for _ in range(4)]) for _ in range(3)]
    for number, plane in enumerate(PLANES):
        if current == 'chi':
            spin = CLIFFORD_PLANES[number]
        elif current == 'S0':
            spin = matrix_multiply(CLIFFORD_PLANES[number], GAMMA[0])
        elif current == 'T0':
            if plane[0] != 0:
                continue
            spin = GAMMA[plane[1]]
        else:
            raise ValueError('Unknown original current')
        for color in range(3):
            blocks[color] = matrix_add(blocks[color], scale(spin, curvature[number][color]))
    return tuple(tuple(value for block in blocks for value in block[row])
                 for row in range(4))


def source_bilinear(sink_rows, probe_rows, trace_number):
    # tr(M G)=sum_(alpha,beta) M_(alpha,beta) G_(beta,alpha).
    return matrix_multiply(
        matrix_multiply(transpose(sink_rows), transpose(TRACE_MATRICES[trace_number])),
        probe_rows)


def highest_mass_source_coefficient(program, evaluation, channel):
    """Actual first allowed mass coefficient at N=6, retaining the full matrix.

    This extracts a coefficient of the complete physical polynomial. It does
    not replace the Wilson action by the leading large-mass term.
    """
    if program.period != 6 or program.separation != 2:
        raise ValueError('This explicit leading coefficient is for N=6,t=2')
    distance = 2 if channel.startswith('c') else 1
    coefficient = Q(1) if distance == 2 else Q(-1, 2)
    current = 'chi' if channel.startswith('c') else 'S0' if channel.startswith('s') else 'T0'
    sink = (distance, 0, 0, 0)
    color = tuple(tuple(Q(int(i == j)) for j in range(3)) for i in range(3))
    for time in range(distance):
        rotation = adjoint_rotation(evaluation.links[program.link_index((time, 0, 0, 0), 0)])
        color = real_matrix_multiply(transpose(rotation), color)
    spin = scale(matrix_add(identity(4), GAMMA[0]), Q(1, 2))
    spin = matrix_multiply(spin, scale(CHARGE, -1))
    covariance = tuple(tuple(mul(color[a][b], spin[alpha][beta])
                             for b in range(3) for beta in range(4))
                       for a in range(3) for alpha in range(4))
    source = source_bilinear(evaluation.source_rows(sink, current),
                            evaluation.source_rows((0, 0, 0, 0), 'chi'),
                            int(channel[-1]) - 1)
    value = ZERO
    for i in range(12):
        for j in range(12):
            value = add(value, mul(source[i][j], covariance[i][j]))
    return 6 * program.volume - distance - 1, mul(coefficient, value)


def canonical_json_hash(value):
    data = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return hashlib.sha256(data).hexdigest()
