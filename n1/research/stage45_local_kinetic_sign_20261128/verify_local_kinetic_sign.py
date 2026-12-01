"""Exact bulk bound and compact Wilson kinetic sign and Wick replay."""

from fractions import Fraction
from itertools import product
from math import factorial, pi

import numpy as np


def arctan_bounds(denominator, terms):
    expansion = [Fraction((-1)**k, (2*k+1) * denominator**(2*k+1))
                 for k in range(terms+1)]
    a, b = sum(expansion[:-1]), sum(expansion)
    return min(a, b), max(a, b)


def fixed_sines(count, precision):
    lower5, upper5 = arctan_bounds(5, 22)
    lower239, upper239 = arctan_bounds(239, 22)
    pi_lower = 16 * lower5 - 4 * upper239
    pi_upper = 16 * upper5 - 4 * lower239
    assert 3 < pi_lower < pi_upper < Fraction(22, 7)
    lower, upper = [], []
    for j in range(count + 1):
        a, b = pi_lower * j / count, pi_upper * j / count
        low = high = Fraction(1)
        for k in range(1, 16):
            first = a ** (2*k) / factorial(2*k)
            last = b ** (2*k) / factorial(2*k)
            if k % 2:
                low -= last
                high -= first
            else:
                low += first
                high += last
        high += b**32 / factorial(32)
        start, end = precision * (1-high) / 2, precision * (1-low) / 2
        lower.append(max(0, start.numerator // start.denominator))
        upper.append(min(precision, -(-end.numerator // end.denominator)))
    return lower, upper


def rigorous_bulk_loss():
    count = 16
    unit = 1 << 14
    inverse_precision = 1 << 18
    lower, upper = fixed_sines(count, unit)
    result = 0
    cells = 0
    for indices in product(range(count), repeat=4):
        if sum(lower[i] for i in indices) < unit:
            continue
        # Entire cell has w=2X>=2. The mixing density is decreasing in
        # each squared sine, so use conservative upper corner values.
        xs = [upper[i+1] for i in indices]
        total = sum(xs)
        y = total**2 - sum(x*x for x in xs)
        numerator = unit * (3*unit*total - y)
        denominator = 4*total*(unit*total + y)
        assert numerator >= 0
        result += (inverse_precision * numerator) // denominator
        cells += 1
    bound = Fraction(result, inverse_precision * count**4)
    assert bound > Fraction("0.080")
    print(f"Bulk physical kinetic gain lower bound {float(bound):.9f} "
          f"from {cells} rational cells; scalar-preconditioned mass ceiling <0.625.")


def approximate_kinetic_coefficients():
    count = 40
    x = np.sin(pi * (np.arange(count) + 0.5) / (2*count))**2
    a, b, c = x[:, None, None], x[None, :, None], x[None, None, :]
    sum3 = a + b + c
    square3 = a*a + b*b + c*c
    mus = np.array([0., .02, .1, .5])
    result = np.zeros(len(mus))
    for d in x:
        total = sum3 + d
        square = square3 + d*d
        w = 2*total
        s2 = 4*(total-square)
        trace = 3-total+square/total
        for j, mu in enumerate(mus):
            result[j] += np.sum(.75/total + trace/(2*total)
                                * w/(w*(w+mu)+s2))
    result /= count**4
    assert np.all(np.diff(result) < 0) and .650 < result[0] < .652
    print("Midpoint kinetic mass coefficients:",
          ", ".join(f"mu={u:g}: {y:.7f}" for u, y in zip(mus, result)))


def spin_matrices():
    pauli = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]),
             np.diag([1, -1])]
    return [np.kron(pauli[0], p) for p in pauli] + [np.kron(pauli[1], np.eye(2))]


def rotation(axis, theta):
    x, y = (axis+1) % 3, (axis+2) % 3
    matrix = np.eye(3)
    matrix[x, x] = matrix[y, y] = np.cos(theta)
    matrix[x, y], matrix[y, x] = -np.sin(theta), np.sin(theta)
    return matrix


def real_part(matrix):
    return (matrix + matrix.conj().T) / 2


def compact_replay():
    n, t, mu, kappa = 8, .08, .03, .1
    links = [rotation(axis, theta) for axis, theta in
             ((0, .02), (1, .03), (2, .04), (0, 0.))]
    assert np.linalg.norm(links[0] @ links[1] - links[1] @ links[0]) > 1e-4
    gammas = spin_matrices()
    identity = np.eye(12)
    min_w, gap = np.inf, np.inf
    diagonal = np.zeros(12)
    for indices in product(range(n), repeat=4):
        momentum = (2*pi/n) * (np.array(indices) + np.array([0., 0., 0., .5]))
        shifts = [np.exp(1j*p)*u for p, u in zip(momentum, links)]
        w = np.kron(4*np.eye(3)-sum(real_part(u) for u in shifts), np.eye(4))
        a = sum(np.kron((u-u.conj().T)/2, g) for u, g in zip(shifts, gammas))
        h = w + mu*identity
        j = w + a.conj().T @ np.linalg.solve(h, a)
        g = np.linalg.inv(h+a)
        low = j-t*identity
        d_t = w-t*identity+a
        reduction = identity-(mu+t)*g
        np.testing.assert_allclose(real_part(g), np.linalg.inv(j+mu*identity), atol=1e-12)
        np.testing.assert_allclose(g @ (j+mu*identity) @ g.conj().T, np.linalg.inv(h),
                                   atol=1e-12)
        np.testing.assert_allclose(np.linalg.inv(d_t),
                                   g+(mu+t)*g @ np.linalg.solve(reduction, g),
                                   atol=1e-12)
        diagonal += np.diag(np.linalg.inv(h)+(mu+t)*g @ np.linalg.solve(
            real_part(reduction), g.conj().T)).real
        min_w = min(min_w, np.linalg.eigvalsh(w-t*identity)[0])
        gap = min(gap, np.linalg.eigvalsh(low)[0])
    h_max = max(diagonal)/n**4
    assert min_w < -0.002 and gap > kappa and h_max < 1.
    print(f"Actual noncommuting compact thermal links: W-t minimum {min_w:+.8f}, "
          f"J_mu-t minimum {gap:.8f}, max original Gram {h_max:.8f}.")


if __name__ == "__main__":
    rigorous_bulk_loss()
    approximate_kinetic_coefficients()
    compact_replay()
