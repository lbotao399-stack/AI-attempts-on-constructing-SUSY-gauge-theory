"""Direct original-link/constant noncommuting-link computation for the thermal 3^4 torus."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

import numpy as np
import sympy as sp


def calculate():
    prime = next(p for p in range(2000005, 2100000, 12) if sp.isprime(p))
    generator = int(sp.primitive_root(prime))
    imaginary = pow(generator, (prime - 1) // 4, prime)
    sixth = pow(generator, (prime - 1) // 6, prime)
    cosines = np.array([(pow(sixth, j, prime) + pow(sixth, -j, prime))
                        * pow(2, -1, prime) % prime for j in range(6)])
    sines = np.array([(pow(sixth, j, prime) - pow(sixth, -j, prime))
                      * pow(2 * imaginary, -1, prime) % prime for j in range(6)])
    sx = np.array([[0, 1], [1, 0]])
    sy = np.array([[0, -imaginary], [imaginary, 0]]) % prime
    sz = np.diag([1, -1])
    eye = np.eye(4, dtype=np.int64)
    gammas = np.array([np.kron(sx, t) for t in (sx, sy, sz)]
                      + [np.kron(sy, np.eye(2, dtype=np.int64))]) % prime
    modes = np.array(list(product(range(-1, 2), repeat=4)))
    momenta = 2 * modes + np.array([1, 0, 0, 0])
    cos_twice = np.array([2, 1, -1, -2, -1, 1])
    sin_sq_four = np.array([0, 3, 3, 0, 3, 3])

    def matmul(*matrices):
        out = matrices[0]
        for other in matrices[1:]:
            out = (out @ other) % prime
        return out

    def trace(matrices):
        return np.trace(matrices, axis1=-2, axis2=-1)

    def vector(angles):
        return np.einsum('nm,mij->nij', sines[angles % 6], gammas) % prime

    def free(angles):
        real = 8 - cos_twice[angles % 6].sum(axis=1)
        sine_sq = sin_sq_four[angles % 6].sum(axis=1)
        red = (real * pow(2, -1, prime)) % prime
        return ((red[:, None, None] * eye - imaginary * vector(angles)) % prime,
                real * real + sine_sq, sine_sq)

    def restore(traces, scale):
        residues = traces * scale % prime
        return np.where(residues <= prime // 2, residues, residues - prime)

    red, four_d, sine_sq = free(momenta)
    denominator = 12 * sum(Fraction(int(s), int(d)) for s, d in zip(sine_sq, four_d))
    nonzero = Counter()
    # With Hermitian color generators the trace over three gauge colors gives six.
    for delta in modes:
        if not np.any(delta):
            continue
        other = momenta + 2 * delta
        mid = (momenta + delta) % 6
        red_other, four_d_other, _ = free(other)
        diff = (vector(momenta) - vector(other)) % prime
        for axis, gamma in enumerate(gammas):
            # delta F from site momenta p,q; delta G_qp=-G_q*(delta D_qp)*G_p.
            blade = (matmul(diff, gamma) - matmul(gamma, diff)) % prime
            f_vertex = (-cosines[mid[:, axis], None, None] * blade % prime
                        * pow(2, -1, prime)) % prime
            d_vertex = (sines[mid[:, axis], None, None] * eye
                        + ((imaginary * cosines[mid[:, axis]]) % prime)[:, None, None]
                        * gamma) % prime
            numerator = -trace(matmul(f_vertex, red_other, d_vertex, red))
            nums = restore(numerator, 32)
            # 2^5 clears all half-angles and the Clifford trace pairs every sqrt(3).
            # The absolute bound is 32*4*4*9^2 < prime/2.
            assert max(abs(nums)) <= 32*4*4*9**2
            qsquared = 3 * int(np.sum(delta * delta))
            for num, den in zip(nums, four_d * four_d_other * qsquared):
                nonzero[int(den)] += int(num)

    harmonic = Counter()
    # Uniform U_r=exp(t J_1), U_s=exp(t J_2) produces a unit curvature
    # in exactly one color and plane at order t^2. At order t^4 only
    # F_2 G_0 delta D_1 G_0 delta D_1 G_0 contributes to its spin trace.
    legs = [(cosines[momenta[:, i] % 6, None, None] * gammas[i]
             - ((imaginary * sines[momenta[:, i] % 6]) % prime)[:, None, None] * eye)
            % prime for i in range(4)]
    for i, j in combinations(range(4), 2):
        ci = cosines[momenta[:, i] % 6]
        cj = cosines[momenta[:, j] % 6]
        kernel = (matmul(legs[j], red, legs[i]) - matmul(legs[i], red, legs[j])) % prime
        numerator = (ci * cj % prime) * trace(matmul(gammas[i], gammas[j], red, kernel, red))
        nums = restore(numerator % prime, 128)
        assert max(abs(nums)) <= 128*4*2*9**3
        for num, den in zip(nums, four_d**3):
            harmonic[int(den)] += int(num)

    # Each free denominator in original units is four_d/4.
    transverse = -Fraction(6, 81) / denominator * sum(
        Fraction(16 * n, 32 * d) for d, n in nonzero.items())
    constant = -Fraction(1, 81) / denominator * sum(
        Fraction(64 * n, 128 * d) for d, n in harmonic.items())
    return denominator / 12, transverse, constant


if __name__ == '__main__':
    spinless, transverse, constant = calculate()
    print('Free spin/color-reduced denominator', spinless)
    print('Nonzero modes from original-link derivatives', transverse)
    print('Harmonic modes from uniform noncommuting links', constant)
    assert transverse == -Fraction(9508923146618939, 48503752173893016)
    assert constant == -Fraction(574322830011587, 158739552569104416)
    print('Full signed zero coefficient', transverse + constant)
