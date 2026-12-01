"""Exact continuum two-gluon/one-gluino Ward coefficient, without shell conditions.

Scope: this program verifies the continuum Clifford and color algebra that a
future lattice mixed Ward calculation must reproduce. It does NOT verify a
lattice mixed Ward equation, a blocked interaction vertex, spatial locality,
supersymmetry closure, or existence of an interacting continuum limit.

Conventions are those of ward_vertices.py and blocked_dirac.py: four Euclidean
gamma matrices in the chiral basis, partial_mu -> i p_mu, and the linear gluino
variation R(p,e) = -i [gamma.p, gamma.e]/2. The gauge variation is
delta A_mu = -chi^T C gamma_mu xi. The common external factor chi^T C on the
left and the odd parameter xi on the right are suppressed in the matrices below.

Use unrestricted momenta r+p+q=0, with the gluino at r and gauge polarizations
e,f at p,q. Fix the three SU(2) colors in an order with f^{abc}=+1. The cubic
gauge action is f^{abc} (partial_mu A_nu^a) A_mu^b A_nu^c; its contribution is
derived by summing all six signed color permutations, rather than inserting a
precomputed three-gluon vertex. The Majorana Yukawa action is
chi^{a T} C gamma_mu f^{abc} A_mu^b chi^c / 2. Its two varied fermion legs give
gamma.e R(q,f) - gamma.f R(p,e), including their relative Grassmann/color sign.
Finally, delta_1 chi^a(p+q) = -[gamma.e,gamma.f] xi/2 contributes
-i gamma.(p+q) [gamma.e,gamma.f]/2 through the free fermion action.

The program tests all 16 ordered polarization pairs and all 16 matrix entries
as exact polynomials in eight independent momentum components. No mass-shell,
transversality, or equation-of-motion condition is imposed. A negative control
omits the nonlinear gluino variation and requires exactly 96 nonzero entries.

Run from the project root: python3 -I -B n1/mixed_ward_continuum.py
"""

from itertools import permutations

from sympy import I, Matrix, Poly, eye, expand, kronecker_product, symbols, zeros
from sympy.physics.matrices import msigma


gamma = tuple(kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)) + (
    kronecker_product(msigma(1), eye(2)),
)


def slash(p):
    return sum((component * g for component, g in zip(p, gamma)), zeros(4))


def commutator(a, b):
    return a * b - b * a


def permutation_sign(order):
    return (-1) ** sum(
        order[i] > order[j] for i in range(3) for j in range(i + 1, 3)
    )


def three_gluon_variation(momentum, e, f):
    # S_3,g = f^{abc} (partial_mu A_nu^a) A_mu^b A_nu^c.
    # Color 0 is varied: A^0_sigma -> -chi^T C gamma_sigma xi.
    result = zeros(4)
    for sigma in range(4):
        vectors = (eye(4)[:, sigma], e, f)
        coefficient = 0
        for a, b, c in permutations(range(3)):
            coefficient += (
                I * permutation_sign((a, b, c))
                * momentum[a].dot(vectors[b]) * vectors[a].dot(vectors[c])
            )
        result -= coefficient * gamma[sigma]
    return result


def verify():
    p = Matrix(symbols("p1:5"))
    q = Matrix(symbols("q1:5"))
    r = -p - q
    variables = tuple(p) + tuple(q)
    checks = 0
    nonzero_pieces = 0
    for mu in range(4):
        for nu in range(4):
            e, f = eye(4)[:, mu], eye(4)[:, nu]
            r_p = -I * commutator(slash(p), slash(e)) / 2
            r_q = -I * commutator(slash(q), slash(f)) / 2
            gauge = three_gluon_variation((r, p, q), e, f)
            yukawa = slash(e) * r_q - slash(f) * r_p
            nonlinear = -I * slash(p + q) * commutator(slash(e), slash(f)) / 2
            for entry in gauge + yukawa + nonlinear:
                assert Poly(expand(entry), *variables).is_zero
                checks += 1
            nonzero_pieces += sum(
                not Poly(expand(entry), *variables).is_zero
                for entry in gauge + yukawa
            )
    assert checks == 256
    assert nonzero_pieces == 96
    print(f"Mixed continuum Ward: {checks} exact symbolic matrix entries vanish.")
    print(
        f"Without nonlinear gluino variation: {nonzero_pieces} entries remain nonzero."
    )


if __name__ == "__main__":
    verify()
