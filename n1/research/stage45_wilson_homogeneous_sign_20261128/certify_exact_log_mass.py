"""Certify that the leading crossing mass moves with a common link scaling."""

import numpy as np

from certify_asymptotic_homogeneous import (
    Pair, adj_column_zero, blocks, centered_powers, context, cross, off,
    polynomial, spin_scalar, turn_mod, weyl,
)
from symbolic_base import p0


def check_mass_derivative():
    p, imaginary, root = 109, 33, 1
    assert imaginary**2 % p == p - 1 and polynomial(root) % p == 0
    Pair.modulus = p
    amplitudes, derivative_f, derivative_c, pauli = context(p, imaginary, root)
    identity = np.eye(3, dtype=np.int64)
    zero_momentum = (0, 0, 0, 0)

    def color_terms(momentum, links):
        return [Pair(q * identity + imaginary * cross(a), q * identity - imaginary * cross(a))
                for q, a in zip(momentum, links)]

    def symbol(terms):
        conjugate_pauli = pauli * np.array([1, -1, 1])[:, None, None]
        return Pair(weyl([term.a for term in terms], imaginary, pauli, p),
                    weyl([term.b for term in terms], -imaginary, conjugate_pauli, p))

    h = color_terms(tuple(turn_mod(q, p) for q in p0), amplitudes)
    hf = color_terms(zero_momentum, derivative_f)
    hc = color_terms(zero_momentum, derivative_c)
    hd = color_terms(zero_momentum, amplitudes)
    k = symbol(h)
    r, ell = adj_column_zero(k), adj_column_zero(k.H)
    right = (r @ r.H) * (r.H @ r).take(0, 0).inverse()
    left = (ell @ ell.H) * (ell.H @ ell).take(0, 0).inverse()
    zero = Pair(np.zeros((6, 6), dtype=np.int64))
    projection = blocks(left, zero, zero, right)
    reduced_inverse = (off(k) + projection).inverse() - projection
    half = Pair.rational(1, 2)
    imag = Pair(imaginary, -imaginary)

    def projected_derivative(terms):
        value = (ell.H @ symbol(terms) @ r).take(0, 0)
        real = ((value + value.H) * half).a.item()
        imag_part = ((value - value.H) * half * imag.inverse()).a.item()
        return real, imag_part

    a, c = projected_derivative(hf)
    b, d = projected_derivative(hc)
    x, y = projected_derivative(hd)
    determinant = (a*d - b*c) % p
    assert determinant == 25
    inverse = pow(determinant, -1, p)
    fprime = Pair((-x*d + b*y) * inverse)
    cprime = Pair((-a*y + c*x) * inverse)
    cprime.check_equal(Pair(0))
    hprime = [u + fprime*v + cprime*w for u, v, w in zip(hd, hf, hc)]
    dirac_prime = off(symbol(hprime))
    (projection @ dirac_prime @ projection).check_equal(
        Pair(np.zeros((12, 12), dtype=np.int64)))
    projection_prime = -projection @ dirac_prime @ reduced_inverse - (
        reduced_inverse @ dirac_prime @ projection)
    w2 = half * spin_scalar(sum(centered_powers(h, 2)))
    w2_prime = half * spin_scalar(sum(u @ v + v @ u for u, v in zip(h, hprime)))
    w2_full = blocks(w2, zero, zero, w2)
    w2_prime_full = blocks(w2_prime, zero, zero, w2_prime)
    tau_prime = half * (projection_prime @ w2_full + projection @ w2_prime_full).trace()
    assert tau_prime.a.item() == tau_prime.b.item() != 0
    print(f"Nonzero leading mass derivative under common link scaling {tau_prime.a.item()} modulo {p}.")


if __name__ == "__main__":
    check_mass_derivative()
