"""Rational continuum input for the homogeneous Wilson sign certificate."""

import sympy as sp


Q = sp.Rational
f, c = sp.symbols("f c", real=True)
p0 = sp.Matrix([2, 0, 0, Q(3, 2)])
pauli = (
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -sp.I], [sp.I, 0]]),
    sp.diag(1, -1),
)
rotate_14 = sp.Matrix([
    [Q(3, 5), 0, 0, Q(-4, 5)],
    [0, 1, 0, 0],
    [0, 0, 1, 0],
    [Q(4, 5), 0, 0, Q(3, 5)],
])
rotate_13 = sp.Matrix([
    [Q(5, 13), 0, Q(12, 13), 0],
    [0, 1, 0, 0],
    [Q(-12, 13), 0, Q(5, 13), 0],
    [0, 0, 0, 1],
])
rotate_23 = sp.Matrix([
    [1, 0, 0, 0],
    [0, Q(3, 5), Q(-4, 5), 0],
    [0, Q(4, 5), Q(3, 5), 0],
    [0, 0, 0, 1],
])
rotation = rotate_23 * rotate_13 * rotate_14
rotated_amplitudes = Q(5, 2) * sp.Matrix([
    [Q(3, 10), 0, 0],
    [0, Q(2, 5), 0],
    [0, 0, c],
    [Q(3, 25), Q(1, 20), f],
])
amplitudes = rotation.T * rotated_amplitudes


def cross(vector):
    x, y, z = vector
    return sp.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])


def weyl_symbol(momentum, links):
    h = [momentum[i] * sp.eye(3) + sp.I * cross(links[i, :]) for i in range(4)]
    return sp.kronecker_product(sp.eye(2), h[3]) + sp.I * sum(
        (sp.kronecker_product(pauli[i], h[i]) for i in range(3)), sp.zeros(6)
    )


K = weyl_symbol(p0, amplitudes.subs(c, 0))
