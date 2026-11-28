#!/usr/bin/env python3
"""Exact modular nonvanishing test with the complete original N=36 free law.

Every finite thermal Fourier label, spinor and adjoint color is retained.
Reduction modulo a prime proves nonzero over Q(i); it proves no ordered sign.
The observable here is the local cubic-source correlation, not the spatially
summed original mass readout and not an interacting physical gauge integral.
"""
from pathlib import Path
from itertools import permutations
from math import isqrt
from fractions import Fraction
import argparse
import hashlib
import importlib.util
import json
import numpy as np
import sympy as s

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location('original_flat_jets', HERE/'verify_original_flat_generator_jets.py')
LOCAL = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(LOCAL)
MODULUS = 100000081
N = 36


def scalar(value, imaginary_unit):
    value = s.expand(value)
    real, imaginary = value.as_real_imag()
    def rat(v):
        n, d = v.as_numer_denom()
        return int(n) * pow(int(d), -1, MODULUS) % MODULUS
    return (rat(real)+imaginary_unit*rat(imaginary)) % MODULUS


def matrix(value, imaginary_unit):
    return np.array([[scalar(v, imaginary_unit) for v in row] for row in value.tolist()], dtype=np.int64)


def power_array(value, exponent):
    result = np.ones_like(value)
    while exponent:
        if exponent % 2:
            result = (result*value) % MODULUS
        value = (value*value) % MODULUS
        exponent //= 2
    return result


def translate(value, direction, step):
    result = np.roll(value, -step, axis=direction)
    if direction == 0:
        seam = [slice(None)]*4
        seam[0] = -1 if step == 1 else 0
        result[tuple(seam)] *= -1
    return result % MODULUS


def complete_covariance(mass_sign):
    p = MODULUS
    assert p > 2 and all(p%d for d in range(2, isqrt(p)+1))
    factors = [2, 3, 5, 138889]
    assert 100000080 == 2**4 * 3**2 * 5 * 138889
    assert all(pow(17, (p-1)//q, p) != 1 for q in factors)
    assert pow(17, p-1, p) == 1
    assert all(all(q%d for d in range(2, isqrt(q)+1)) for q in factors)
    assert 6*64*(p-1)**2 < 2**63
    root = pow(17, (p-1)//(2*N), p)
    assert pow(root, 2*N, p) == 1
    assert pow(root, N, p) == p-1
    assert all(pow(root, 2*N//q, p) != 1 for q in [2, 3])
    imaginary_unit = pow(17, (p-1)//4, p)
    assert imaginary_unit*imaginary_unit % p == p-1
    half = pow(2, -1, p)
    mass = mass_sign*pow(2592, -1, p) % p
    momenta = [[pow(root, 2*k+(1 if mu==0 else 0), p) for k in range(N)] for mu in range(4)]
    cosine = [[(z+pow(z, -1, p))*half % p for z in zs] for zs in momenta]
    vector = [[(pow(z, -1, p)-z)*half % p for z in zs] for zs in momenta]
    shape = (N,)*4
    scalar_part = np.full(shape, mass, dtype=np.int64)
    vector_parts = []
    for mu in range(4):
        broadcast = [1]*4
        broadcast[mu] = N
        scalar_part = (scalar_part+1-np.array(cosine[mu], dtype=np.int64).reshape(broadcast)) % p
        vector_parts.append(np.broadcast_to(np.array(vector[mu], dtype=np.int64).reshape(broadcast), shape))
    denominator = (scalar_part*scalar_part) % p
    for value in vector_parts:
        denominator = (denominator-value*value) % p
    assert np.all(denominator != 0), 'Choose another certified prime; no prime-field zero is discarded.'
    inverse = power_array(denominator, p-2)
    assert np.all((denominator*inverse) % p == 1)
    transform = np.array([[pow(root, 2*x*k, p)*pow(N, -1, p) % p for k in range(N)] for x in range(N)], dtype=np.int64)
    phase = np.array([pow(root, x, p) for x in range(N)], dtype=np.int64).reshape(N, 1, 1, 1)
    position = []
    for value in [scalar_part]+vector_parts:
        value = (value*inverse) % p
        for mu in range(4):
            value = np.moveaxis(np.tensordot(transform, value, axes=(1, mu)), 0, mu) % p
        position.append((value*phase) % p)
    # Complete D_W G = 1 in the scalar, four vector, and all six
    # bivector Clifford coefficients, including both thermal seam signs.
    scalar_residual = ((mass+4)*position[0]) % p
    vector_residual = [((mass+4)*position[mu+1]) % p for mu in range(4)]
    forward = [[translate(value, mu, 1) for mu in range(4)] for value in position]
    reverse = [[translate(value, mu, -1) for mu in range(4)] for value in position]
    for mu in range(4):
        scalar_residual = (scalar_residual-half*(forward[0][mu]+reverse[0][mu]) + half*(forward[mu+1][mu]-reverse[mu+1][mu])) % p
        for nu in range(4):
            vector_residual[nu] = (vector_residual[nu]-half*(forward[nu+1][mu]+reverse[nu+1][mu])) % p
        vector_residual[mu] = (vector_residual[mu]+half*(forward[0][mu]-reverse[0][mu])) % p
    assert scalar_residual[(0, 0, 0, 0)] == 1 and np.count_nonzero(scalar_residual) == 1
    assert all(np.count_nonzero(value)==0 for value in vector_residual)
    for mu in range(4):
        for nu in range(mu+1, 4):
            value = (forward[nu+1][mu]-reverse[nu+1][mu]-forward[mu+1][nu]+reverse[mu+1][nu]) % p
            assert np.count_nonzero(value) == 0
    gamma = [matrix(g, imaginary_unit) for g in LOCAL.GAMMA]
    charge_inverse = matrix(LOCAL.CHARGE.inv(), imaginary_unit)
    cache = {}
    def covariance(displacement):
        if displacement in cache:
            return cache[displacement]
        sign = -1 if (displacement[0]//N) % 2 else 1
        indices = tuple(v % N for v in displacement)
        value = int(position[0][indices])*np.eye(4, dtype=np.int64)
        for mu in range(4):
            value = (value+int(position[mu+1][indices])*gamma[mu]) % p
        value = sign*(value@charge_inverse) % p
        cache[displacement] = value
        return value
    covariance.position_coefficients = position
    return covariance, imaginary_unit, {
        'modulus': p, 'certified_prime': True, 'primitive_generator': 17,
        'all_thermal_fourier_labels': N**4, 'full_original_fermion_coordinates': 12*N**4,
        'free_inverse_Clifford_residuals_checked': 11*N**4,
        'exact_original_bare_mass': str(Fraction(mass_sign, 2592)),
        'discarded_fourier_labels': 0,
    }


def source_terms(imaginary_unit):
    terms = []
    for (mu, nu), edges in LOCAL.incidence().items():
        source = matrix(LOCAL.GAMMA[mu]*LOCAL.GAMMA[nu], imaginary_unit)
        for (base, direction), incidence in edges.items():
            target = LOCAL.shift(base, direction, 1)
            bilinear = matrix(LOCAL.CHARGE*(s.eye(4)-LOCAL.GAMMA[direction]), imaginary_unit)
            # -ad(T_a)_(b,c)=epsilon_(a,b,c); the remaining tensor has +C.
            tensor = np.einsum('os,tu->ostu', source, bilinear) % MODULUS
            tensor = tensor*scalar(incidence, imaginary_unit) % MODULUS
            terms.append(((LOCAL.ZERO, base, target), tensor))
    assert len(terms) == 48
    return terms


def correlation(covariance, imaginary_unit, displacement):
    p = MODULUS
    terms = source_terms(imaginary_unit)
    result = np.zeros((4, 4), dtype=np.int64)
    for left_sites, left_tensor in terms:
        for right_sites, right_tensor in terms:
            right = np.transpose(right_tensor, (1, 2, 3, 0))
            for permutation in permutations(range(3)):
                cross = [covariance(tuple(displacement[d]+left_sites[i][d]-right_sites[permutation[i]][d] for d in range(4))) for i in range(3)]
                value = np.transpose(right, permutation+(3,))
                value = np.einsum('ia,abco->ibco', cross[0], value) % p
                value = np.einsum('jb,ibco->ijco', cross[1], value) % p
                value = np.einsum('kc,ijco->ijko', cross[2], value) % p
                result = (result-6*(left_tensor.reshape(4, 64)@value.reshape(64, 4))) % p
    return result


def run(mass_sign):
    covariance, imaginary_unit, evidence = complete_covariance(mass_sign)
    separation = (N//3, 0, 0, 0)
    value = correlation(covariance, imaginary_unit, separation)
    assert np.count_nonzero(value) > 0, 'No nonzero claim if the complete spinor matrix vanishes.'
    evidence.update({
        'input_commit': LOCAL.INPUT_COMMIT,
        'observable': 'complete local cubic chi-source correlation',
        'separation': list(separation),
        'complete_spinor_matrix_mod_prime': value.tolist(),
        'coefficient_check_sha256': hashlib.sha256((HERE/'verify_original_flat_generator_jets.py').read_bytes()).hexdigest(),
        'nonzero_over_Q_i': True,
        'spatial_sink_sum_evaluated': False,
        'physical_interacting_gauge_integral_evaluated': False,
        'ordered_sign_established': False,
        'all_passed': True,
    })
    return evidence


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--negative-mass', action='store_true')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = run(-1 if args.negative_mass else 1)
    target = HERE/('complete_thermal_cubic_covariance_negative.json' if args.negative_mass else 'complete_thermal_cubic_covariance_positive.json')
    if args.check:
        assert json.loads(target.read_text()) == result
    else:
        target.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'N': N, 'mass': result['exact_original_bare_mass'], 'modulus': MODULUS, 'nonzero_over_Q_i': True, 'ordered_sign_established': False, 'physical_gauge_integral_evaluated': False}))
