"""Exact Clifford, longitudinal Ward and Brillouin moment checks for r=1."""

import sys
from itertools import combinations

import sympy as sp


pauli = (
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -sp.I], [sp.I, 0]]),
    sp.diag(1, -1),
)
gamma = [sp.kronecker_product(pauli[0], axis) for axis in pauli]
gamma.append(sp.kronecker_product(pauli[1], sp.eye(2)))
for i in range(4):
    for j in range(4):
        assert gamma[i] * gamma[j] + gamma[j] * gamma[i] == 2 * int(i == j) * sp.eye(4)

adjoint = [sp.Matrix(3, 3, lambda j, k: -sp.I * sp.LeviCivita(i, j, k)) for i in range(3)]
assert sum((generator**2 for generator in adjoint), sp.zeros(3)) == 2 * sp.eye(3)

sine = sp.symbols('s:4', real=True)  # sine and cosine of the half angles
cosine = sp.symbols('c:4', real=True)
momentum = [2 * s * c for s, c in zip(sine, cosine)]
wilson = 2 * sum(s**2 for s in sine)
dirac = wilson * sp.eye(4) + sp.I * sum((q * axis for q, axis in zip(momentum, gamma)), sp.zeros(4))
vertices = [s * sp.eye(4) + sp.I * c * axis for s, c, axis in zip(sine, cosine, gamma)]
longitudinal = sum((2 * s * vertex for s, vertex in zip(sine, vertices)), sp.zeros(4))
assert (longitudinal - dirac).expand() == sp.zeros(4)
for s, c, q, vertex in zip(sine, cosine, momentum, vertices):
    trace = (vertex * dirac.H * vertex).trace() / 4
    assert sp.expand(trace - ((s**2 - c**2) * wilson + q**2)) == 0

u = sp.symbols('u:4')  # u_mu = 1 - cos(k_mu)
hatsq = 2 * sum(u)
fermion_denominator = sum(2 * val - val**2 for val in u) + sum(u)**2
assert sp.expand(fermion_denominator - hatsq - 2 * sum(x*y for x, y in combinations(u, 2))) == 0
# The quadratic longitudinal contraction is hatsq/2, equal to the Wilson term.
# With sum khat*V == D, the exchange trace is tr(D D^dagger D)/(4 F)=W.
assert sp.expand(hatsq / 2 - sum(u)) == 0
assert sp.expand(4*hatsq - fermion_denominator
                 - 2*sum(x+y-x*y for x, y in combinations(u, 2))) == 0
point = sp.Matrix([1, -2, 2, 0])
transverse = sp.eye(4) - point*point.T / point.dot(point)
assert transverse**2 == transverse and transverse.trace() == 3 and transverse*point == sp.zeros(4, 1)


def average(polynomial):
    """Independent one-axis Haar moments through degree two."""
    moments = (1, 1, sp.Rational(3, 2))
    return sum(coefficient * sp.prod(moments[p] for p in powers)
               for powers, coefficient in sp.Poly(polynomial, *u).terms())


assert (average(hatsq), average(fermion_denominator)) == (8, 20)
assert -2 * (1 / average(hatsq) + 2 / average(fermion_denominator)) == -sp.Rational(9, 20)
print('Wilson one-loop Clifford traces, adjoint Casimir, longitudinal identity, and exact Jensen endpoint verified.')


def midpoint_cubature(size):
    """Integrate the fourth angle analytically; use midpoints on the other three."""
    import numpy as np

    # 2 sin² avoids cancellation in 1-cos near the integrable corner singularity.
    nodes = 2 * np.sin((np.arange(size) + 0.5) * np.pi / (2 * size))**2
    pair_sum = nodes[:, None] + nodes[None, :]
    pair_product = nodes[:, None] * nodes[None, :]
    total = 0.0
    for first in nodes:
        axis_sum = first + pair_sum
        gauge = 2 * axis_sum
        fermion = gauge + 2 * (first * pair_sum + pair_product)
        total += (1 / np.sqrt(gauge * (gauge + 4))
                  + 2 / np.sqrt(fermion * (fermion + 4 * (1 + axis_sum)))).sum()
    return 16 * np.pi**2 * total / size**3


if '--cubature' in sys.argv[1:]:
    for size in (32, 64, 128, 256):
        print(f'{size:3d} {midpoint_cubature(size):.9f}')
