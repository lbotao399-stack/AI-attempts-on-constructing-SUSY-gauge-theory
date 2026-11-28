#!/usr/bin/env python3
"""Exact full-spinor checks for the original mixed-Gram remainder bound.

The sixteen-state calculation is an auxiliary complete Fock calculation,
not an interacting Wilson integral. No state or spinor row is omitted.
"""
from pathlib import Path
import hashlib
import json
import sympy as s

HERE = Path(__file__).resolve().parent
GROUPS = []
COUNT = 0


def require(condition):
    global COUNT
    COUNT += 1
    if not bool(condition):
        raise AssertionError(COUNT)


def zero(matrix):
    return all(s.simplify(x) == 0 for x in matrix)


def annihilation(index):
    result = s.zeros(16)
    for occupied in range(16):
        if occupied & (1 << index):
            result[occupied ^ (1 << index), occupied] = (
                -1 if (occupied & ((1 << index)-1)).bit_count() % 2 else 1
            )
    return result


pauli = [s.Matrix([[0, 1], [1, 0]]),
         s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
gamma = [s.BlockMatrix([[s.zeros(2), s.eye(2)],
                        [s.eye(2), s.zeros(2)]]).as_explicit()]
gamma += [s.BlockMatrix([[s.zeros(2), s.I*p],
                         [-s.I*p, s.zeros(2)]]).as_explicit() for p in pauli]
charge = gamma[2]*gamma[0]
reflected = -charge*gamma[0]
start = COUNT
for mu in range(4):
    for nu in range(4):
        require(zero(gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu]
                     -(2*s.eye(4) if mu == nu else s.zeros(4))))
require(zero(reflected.T-reflected))
require(zero(reflected**2-s.eye(4)))
require(zero(-reflected.T*charge-gamma[0]))
require(zero(-reflected.T*charge*gamma[0]-s.eye(4)))
GROUPS.append({'name': 'complete_original_spinor_dictionary',
               'assertions': COUNT-start, 'spinor_outputs': 4})

start = COUNT
c = [annihilation(i) for i in range(4)]
for i in range(4):
    for j in range(4):
        require(zero(c[i]*c[j].H+c[j].H*c[i]
                     -(s.eye(16) if i == j else s.zeros(16))))
z1 = c[0]+(1+s.I)*c[2]+2*c[1].H*c[2]*c[3]
z2 = c[1]-s.I*c[3].H+c[0].H*c[2]*c[3]
chi = [z1, z2, z2.H, -z1.H]
transfer = s.diag(*[s.Rational(j+1, 17) for j in range(16)])


def power(n):
    return s.diag(*[s.Rational(j+1, 17)**n for j in range(16)])


def spin(matrix, columns):
    return [sum((matrix[a, b]*columns[b] for b in range(4)), s.zeros(16))
            for a in range(4)]


def inner(left, right):
    return s.simplify(sum(s.trace(a.H*b) for a, b in zip(left, right)))


def norm2(columns):
    return inner(columns, columns)


def padded(columns):
    return [power(4)*a*power(10) for a in columns]


def readout_at(t, with_gamma):
    columns = [power(t-2)*a*power(36-t-2) for a in chi]
    return inner(chi, spin(gamma[0], columns) if with_gamma else columns)


def ordered_readout(source, matrix):
    probe = [transfer*a*transfer for a in chi]
    original = s.Matrix(4, 4, lambda a, b:
                        -s.trace(power(20)*probe[b]*power(8)*source[a]))
    return s.simplify(s.trace(matrix*original))


require(all(a != s.zeros(16) for a in chi))
require(any(transfer*a-a*transfer != s.zeros(16) for a in chi))
for a in range(4):
    require(zero(chi[a].H-spin(reflected, chi)[a]))
probe = padded([transfer*a*transfer for a in chi])
centered = [(power(2)*a-a*power(2))/2 for a in chi]
derivative = padded(centered)
source_even = s.eye(16)+c[0].H*c[0]/3+c[2].H*c[2]/5
other_chi = [source_even*a*source_even for a in chi]
full_error = spin(gamma[0], [(power(2)*a-a*power(2))/2 for a in other_chi])
error = padded(full_error)
c2 = readout_at(12, False)
c1 = readout_at(12, True)
d2 = (readout_at(13, False)-readout_at(11, False))/2
d1 = (readout_at(13, True)-readout_at(11, True))/2
require(s.simplify(norm2(probe)-c2) == 0)
require(s.simplify(inner(probe, spin(gamma[0], probe))-c1) == 0)
require(s.simplify(inner(probe, derivative)-d2) == 0)
require(s.simplify(inner(probe, spin(gamma[0], derivative))-d1) == 0)
require(s.simplify(norm2(derivative)
                  -(readout_at(10, False)+readout_at(14, False)-2*c2)/4) == 0)
tau1 = ordered_readout(full_error, charge)
tau2 = ordered_readout(full_error, charge*gamma[0])
require(s.simplify(tau1-inner(probe, spin(gamma[0], error))) == 0)
require(s.simplify(tau2-inner(probe, error)) == 0)
require(c2 > abs(c1))
GROUPS.append({'name': 'complete_thermal_centered_current_and_odd_order',
               'assertions': COUNT-start, 'fock_states': 16,
               'canonical_modes': 4, 'spinor_outputs': 4,
               'thermal_period': 36, 'original_centered_separation': 12,
               'scope': 'auxiliary Fock identity check, not a Wilson integral'})

start = COUNT
mixed = s.Matrix([[inner(probe, spin(gamma[0], derivative)),
                   inner(probe, error)],
                  [inner(spin(gamma[0], probe), spin(gamma[0], derivative)),
                   inner(spin(gamma[0], probe), error)]])
require(s.simplify(mixed.det()-(d1*tau1-d2*tau2)) == 0)
second_gram = norm2(derivative)*norm2(error)-abs(inner(spin(gamma[0], derivative), error))**2
require(second_gram >= 0)
require(abs(d1*tau1-d2*tau2)**2 <= (c2**2-c1**2)*second_gram)
require(abs(c1*tau2-c2*tau1)**2 <= c2*(c2**2-c1**2)*norm2(error))
x, y, u, v = s.symbols('x y u v', real=True)
require(s.det(s.Matrix([[x, y], [y, x]])) == x*x-y*y)
require(s.expand((s.Matrix([y, -x]).T*s.Matrix([[x, y], [y, x]])
                  *s.Matrix([y, -x]))[0]-x*(x*x-y*y)) == 0)
require(s.expand((s.Matrix([-v, u]).T*s.Matrix([[x, y], [y, x]])
                  *s.Matrix([-v, u]))[0]-(x*(u*u+v*v)-2*y*u*v)) == 0)
complete_vector = s.Matrix([1, 2, 3, 4])
complete_other = complete_vector+2*gamma[0]*complete_vector
complete_error = ((gamma[0]*complete_vector).dot(complete_other)*gamma[0]*complete_vector
                  -complete_vector.dot(complete_other)*complete_vector)
require(all(a != 0 for a in complete_vector))
require(all(a != 0 for a in complete_other))
require(all(a != 0 for a in complete_error))
value = ((gamma[0]*complete_vector).dot(complete_other)
         *(gamma[0]*complete_vector).dot(complete_error)
         -complete_vector.dot(complete_other)*complete_vector.dot(complete_error))
require(value**2 == (complete_vector.dot(complete_vector)**2
                     -complete_vector.dot(gamma[0]*complete_vector)**2)
        *complete_other.dot(complete_other)*complete_error.dot(complete_error))
GROUPS.append({'name': 'full_mixed_gram_and_matching_determinant_bounds',
               'assertions': COUNT-start,
               'sharp_coefficient_check': 'all four entries retained'})

receipt = {
    'input_commit': 'a539cdbd386742764ec36ba1e963eb8bededdca7',
    'author': 'ChatGPT, GPT-6 Astra Pro, /root',
    'groups_passed': len(GROUPS),
    'assertions_passed': COUNT,
    'groups': GROUPS,
    'checker_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'proof_sha256': hashlib.sha256((HERE/'complete_readout_determinant_bound.md').read_bytes()).hexdigest(),
    'scope': 'exact algebra; no original physical integral or tuning conclusion',
}
assert sum(group['assertions'] for group in GROUPS) == COUNT
(HERE/'complete_readout_determinant_checks.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps(receipt, indent=2))
