#!/usr/bin/env python3
"""Two exact groups for the full Wilson Haar-derivative form.

The full harmonic spaces below are algebraic checks, not a replacement
of the infinite Wilson convolution or an interacting Haar evaluation.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial
import json
import sympy as sp


def zero(matrix):
    if isinstance(matrix, sp.MatrixBase):
        assert matrix.applyfunc(sp.simplify) == sp.zeros(*matrix.shape)
    else:
        assert sp.simplify(matrix) == 0


def kernel_and_form_group():
    I = sp.I
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -I], [I, 0]]),
             sp.diag(1, -1)]
    q = sp.symbols('q0:4', real=True)
    v = sp.symbols('v0:4', real=True)
    beta = sp.symbols('beta', positive=True)
    U = q[0]*sp.eye(2) + I*sum((q[i+1]*pauli[i] for i in range(3)), sp.zeros(2))
    V = v[0]*sp.eye(2) + I*sum((v[i+1]*pauli[i] for i in range(3)), sp.zeros(2))
    for s in pauli:
        right_dagger = I*s*U.H/2
        left_dagger = U.H*I*s/2
        zero(beta*sp.trace(right_dagger*V)/2
             -I*beta*sp.trace(s*U.H*V)/4)
        zero(beta*sp.trace(left_dagger*V)/2
             +I*beta*sp.trace(s*U*V.H)/4)
        zero((sp.trace(s*V*U.H)+sp.trace(s*U*V.H))*sp.eye(4))

    # Full four-output algebra fixture with an independent four-state
    # coefficient space and noncommuting coefficient/source matrices.
    u0 = sp.Rational(3, 5)*sp.eye(2)+I*sp.Rational(4, 5)*pauli[0]
    u1 = sp.Rational(5, 13)*sp.eye(2)+I*sp.Rational(12, 13)*pauli[2]
    unitary = sp.diag(sp.kronecker_product(sp.eye(4), u0),
                      sp.kronecker_product(sp.eye(4), u1))
    half = sp.kronecker_product(sp.Matrix([[2, 1], [1, 2]]), sp.eye(8))
    opposite = half*unitary*half.inv()
    error = opposite-unitary
    zero(opposite.H*opposite-sp.eye(16)
         -error.H*error-unitary.H*error-error.H*unitary)
    Q = sp.Matrix(8, 4, lambda i, j: sp.Rational((i+2)*(j+1)%7-3, 5)
                  + I*sp.Rational((i+1)*(j+3)%11-5, 7))
    lifted = sp.kronecker_product(Q, sp.eye(2))
    coefficient = sp.diag(1, -1, 2, -2)
    coefficient_full = sp.kronecker_product(sp.eye(2), coefficient)
    norm = sp.expand(sp.trace(Q.H*Q))
    error_norm = sp.expand(sp.trace(lifted.H*error.H*error*lifted))
    zero(sp.trace(lifted.H*lifted)-2*norm)
    for s in pauli:
        # The Pauli matrix acts on the lifted column's input index.
        right_pauli = sp.kronecker_product(sp.eye(4), s)
        left_coefficient = sp.kronecker_product(coefficient_full, sp.eye(2))
        value = sp.expand(sp.trace((opposite*lifted).H*left_coefficient
                                  *(opposite*lifted)*right_pauli)/4)
        reference = sp.trace((unitary*lifted).H*left_coefficient
                             *(unitary*lifted)*right_pauli)
        zero(reference)
        # ||coefficient|| = 2. The exact Cauchy bound contains no float.
        residual = sp.simplify(sp.Abs(value)/2-error_norm/4)
        if residual > 0:
            assert sp.simplify(residual**2-norm*error_norm/2) <= 0
    return {'right_kernel_generators': 3, 'left_kernel_generators': 3,
            'original_full_spinor_outputs': 4,
            'coefficient_fixture_states': 4,
            'right_fundamental_input_order_checked': True}


def cleaned(p):
    return {e: c for e, c in p.items() if c}


def add(p, q, scale=Fraction(1)):
    result = dict(p)
    for e, c in q.items():
        result[e] = result.get(e, Fraction(0)) + scale*c
    return cleaned(result)


def coordinate(p, i, count=1, scale=Fraction(1)):
    result = {}
    for e, c in p.items():
        a = list(e); a[i] += count
        result[tuple(a)] = scale*c
    return cleaned(result)


def derivative(p, i):
    result = {}
    for e, c in p.items():
        if e[i]:
            a = list(e); a[i] -= 1
            result[tuple(a)] = e[i]*c
    return cleaned(result)


def laplacian(p, indices=range(4)):
    result = {}
    for i in indices:
        result = add(result, derivative(derivative(p, i), i))
    return result


def monomials3(n):
    if n < 0:
        return []
    return [(a, b, n-a-b, 0)
            for a in range(n+1) for b in range(n-a+1)]


def harmonic_basis(n):
    # Complete Cauchy data at q3=0, including both normal orders.
    output = []
    for normal_order in (0, 1):
        for e in monomials3(n-normal_order):
            p = {e: Fraction(1)}; h = {}; k = 0
            while p:
                h = add(h, coordinate(p, 3, 2*k+normal_order),
                        Fraction((-1)**k, factorial(2*k+normal_order)))
                p = laplacian(p, range(3)); k += 1
            assert not laplacian(h)
            output.append(h)
    assert len(output) == (n+1)**2
    return output


@lru_cache(None)
def haar_moment(e):
    if any(a % 2 for a in e):
        return Fraction(0)
    half = [a//2 for a in e]
    result = Fraction(1, factorial(sum(half)+1))
    for a in half:
        result *= Fraction(factorial(2*a), 4**a*factorial(a))
    return result


def inner(p, q):
    result = Fraction(0)
    for a, ca in p.items():
        for b, cb in q.items():
            result += ca*cb*haar_moment(tuple(x+y for x, y in zip(a, b)))
    return result


def product_parts(h, n, i):
    lower = {e: c/Fraction(2*(n+1)) for e, c in derivative(h, i).items()}
    radial_lower = {}
    for j in range(4):
        radial_lower = add(radial_lower, coordinate(lower, j, 2))
    higher = add(coordinate(h, i), radial_lower, Fraction(-1))
    assert not laplacian(higher)
    assert not laplacian(lower)
    return higher, lower


def bessel_product_coefficient(a, b, power):
    a = abs(a); b = abs(b)
    if power < a+b or (power-a-b) % 2:
        return Fraction(0)
    k = (power-a-b)//2
    return sum((Fraction(1, 2**power*factorial(j)*factorial(a+j)
                        *factorial(k-j)*factorial(b+k-j))
                for j in range(k+1)), Fraction(0))


def harmonic_group():
    data = []
    dimensions = []
    for n in range(7):
        basis = harmonic_basis(n)
        parts = [[product_parts(h, n, i) for i in range(4)] for h in basis]
        for j, h in enumerate(basis):
            for k in range(j+1):
                gram = inner(h, basis[k])
                higher = sum((inner(parts[j][i][0], parts[k][i][0])
                              for i in range(4)), Fraction(0))
                lower = sum((inner(parts[j][i][1], parts[k][i][1])
                             for i in range(4)), Fraction(0))
                # Both fundamental matrix indices give twice the four
                # real-coordinate sum, including every harmonic direction.
                assert 2*higher == Fraction(n+2, n+1)*gram
                assert 2*lower == Fraction(n, n+1)*gram
        data.append((basis, parts)); dimensions.append(len(basis))
    cross_pairs = 0
    for n in range(5):
        for left in data[n][1]:
            for right in data[n+2][1]:
                assert sum((inner(left[i][0], right[i][1])
                            for i in range(4)), Fraction(0)) == 0
                cross_pairs += 1
    for n, k in product(range(9), range(9)):
        power = 2*n+2*k
        actual = (bessel_product_coefficient(n, n, power)
                  -bessel_product_coefficient(n-1, n+1, power))
        expected = Fraction(factorial(2*n+2*k),
                            4**(n+k)*factorial(k)*factorial(2*n+k)
                            *factorial(n+k)*factorial(n+k+1))
        assert actual == expected and expected > 0
    x, y = sp.symbols('x y', positive=True)
    n = sp.symbols('n', nonnegative=True)
    g = (1-x*x)*(1-x)**2/x**2
    zero(sp.diff(g, x)+2*(1-x)*(1-x**3)/x**3)
    direct = ((n+2)/(n+1)*((1/x-1)**2-(x-1)**2)
              +n/(n+1)*((y-1)**2-(1/y-1)**2))
    zero(direct-((n+2)*g-n*g.subs(x, y))/(n+1))
    zero(4*x+x*x-((1+x)**2-(1+x)**-2)
         -x*x*(2*x+3)/(1+x)**2)
    return {'complete_degrees': list(range(7)),
            'complete_harmonic_dimensions': dimensions,
            'complete_harmonic_directions': sum(dimensions),
            'off_degree_full_pairings': cross_pairs,
            'positive_bessel_series_coefficients': 81,
            'both_transport_orders_retained': True,
            'zero_degree_lower_weight_exactly_zero': True}


def main():
    print(json.dumps({'status': 'passed', 'primary_exact_groups': 2,
                      'kernel_and_form_group': kernel_and_form_group(),
                      'complete_harmonic_group': harmonic_group(),
                      'physical_haar_integral_evaluated': False,
                      'physical_insertion_identified_with_derivative_form': False,
                      'physical_endpoint_sign_proved': False,
                      'new_completion_credit': 0}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
