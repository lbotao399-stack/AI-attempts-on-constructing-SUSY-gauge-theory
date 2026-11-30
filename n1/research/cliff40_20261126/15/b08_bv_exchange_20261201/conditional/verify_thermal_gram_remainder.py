#!/usr/bin/env python3
"""Exact finite checks for the full-source thermal Gram remainder.

These checks use auxiliary complete four-spinor arrays. They do not
evaluate physical transfer eigenvalues, Pfaffians, or Haar integrals.
Run with Python 3 and SymPy from any working directory.
"""
import json
from fractions import Fraction

import sympy as sp


def assert_zero(value):
    assert sp.cancel(sp.expand(value)) == 0


def real_pair(left, right):
    return sp.expand(sp.re((left.conjugate().T * right)[0]))


def scalar_identities():
    # Independent polynomial expansion, before imposing the physical Gram law.
    G, H, Q, K, A, C, B, tau = sp.symbols("G H Q K A C B tau", real=True)
    matrix = sp.Matrix([[G, H, Q], [H, K, tau], [Q, tau, A]])
    assert_zero(G * matrix.det() - (G*K-H**2)*(G*A-Q**2)
                + (G*tau-H*Q)**2)
    assert_zero((G*A-Q**2).subs({G: A+2*C+B, Q: A+C}) - (A*B-C**2))
    assert_zero((G*B-(B+C)**2).subs(G, A+2*C+B) - (A*B-C**2))
    assert_zero(((G*tau-H*Q)**2).subs(Q, A+C)
                - (G*tau-H*(A+C))**2)
    # The sharp universal-current constant is the inherited magnetic quarter.
    assert Fraction(156*3*2592, 25*2591) == Fraction(1213056, 64775)
    assert Fraction(1213056, 4*64775) == Fraction(303264, 64775)
    u, v = sp.symbols("u v", positive=True)
    assert_zero(u**2-u*v - ((u-v/2)**2-v**2/4))
    return {
        "complete_three_column_determinant": True,
        "full_electric_magnetic_determinant": True,
        "numerator_sign_and_normalization_identity": True,
        "mass_cap_constants_and_exact_minimization": True,
    }


def exact_thermal_weights():
    # Positive rational r/s; this is an auxiliary identity test only.
    q = sp.symbols("q", positive=True)
    periods = (36, 39, 42, 45)
    for N in periods:
        t = N//3
        # Common scale cancels from this weight test. Both orientations remain.
        forward = q**(N-t-2)
        reverse = q**(t-2)
        ordinary = forward+reverse
        sinh_gap = (q-q**-1)/2
        derivative = (forward-reverse)*sinh_gap
        gamma = ordinary*sinh_gap
        coth = (q**t+1)/(q**t-1)
        correction = 2*(q-q**-1)/(q**t-q**-t)
        assert_zero(gamma-derivative*coth)
        assert_zero(gamma**2/derivative-derivative-ordinary*correction)
        assert_zero((q**t-q**-t)/(q-q**-1)
                    - sum(q**(t-1-2*j) for j in range(t)))
        assert sp.limit(correction, q, 1, dir="+") == sp.Rational(2, t)
        # Independent exact positive-gap examples check the strict bound.
        for ratio in (sp.Rational(1001,1000), sp.Rational(7,5), sp.Rational(3)):
            value = correction.subs(q, ratio)
            assert value > 0
            assert value < sp.Rational(2, t)
        # Degenerate derivative/gamma terms are zero, while ordinary is nonzero.
        assert derivative.subs(q, 1) == 0
        assert gamma.subs(q, 1) == 0
        assert ordinary.subs(q, 1) == 2
    return {"periods": list(periods), "both_arcs": True,
            "exact_correction": True, "sharp_constant": True,
            "equal_gap_derivative_zero_and_ordinary_retained": True}


def full_spinor_fixtures():
    I = sp.I
    gamma0 = sp.Matrix([[0,0,1,0], [0,0,0,1],
                        [1,0,0,0], [0,1,0,0]])
    assert gamma0 == gamma0.conjugate().T
    assert gamma0*gamma0 == sp.eye(4)
    # Full four-spinor columns, including a current-zero / electric-nonzero row.
    rows = [
        (sp.Rational(7,5), sp.Rational(1),
         sp.Matrix([1,I,2,-1]), sp.Matrix([I,2,-1,1+I])),
        (sp.Rational(5,4), sp.Rational(3,4),
         sp.Matrix([1+I,2,3*I,1]), sp.Matrix([2,1-I,I,-2])),
        (sp.Rational(9,8), sp.Rational(1),
         sp.Matrix([2,-I,1+I,3]), sp.Matrix([1,2*I,-3,1])),
        (sp.Rational(4,3), sp.Rational(5,6),
         sp.zeros(4,1), sp.Matrix([3,I,-2,1+I])),
    ]
    # A complete equal-gap ordinary contribution; no derivative value is added.
    equal = [(sp.Rational(1), sp.Matrix([1,2*I,-1,I])),
             (sp.Rational(5,6), sp.Matrix([I,1,2,1-I]))]
    output = []
    for N in (36,39):
        t = N//3
        c2 = G = A = B = C = H = tau2 = correction = 0
        gram = sp.zeros(3,3)
        zero_current_electric = 0
        for r, s, current, electric in rows:
            magnetic = current-electric
            ordinary = r**(N-t-2)*s**(t-2)+s**(N-t-2)*r**(t-2)
            sinh_gap = (r/s-s/r)/2
            derivative = (r**(N-t-2)*s**(t-2)
                          -s**(N-t-2)*r**(t-2))*sinh_gap
            gamma = ordinary*sinh_gap
            assert derivative > 0
            columns = [current, gamma/derivative*gamma0*current, electric]
            for i in range(3):
                for j in range(3):
                    gram[i,j] += derivative*real_pair(columns[i], columns[j])
            c2 += ordinary*real_pair(current,current)
            G += derivative*real_pair(current,current)
            A += derivative*real_pair(electric,electric)
            B += derivative*real_pair(magnetic,magnetic)
            C += derivative*real_pair(electric,magnetic)
            H += gamma*real_pair(current,gamma0*current)
            tau2 += gamma*real_pair(current,gamma0*electric)
            correction += (gamma**2/derivative-derivative)*real_pair(current,current)
            if current == sp.zeros(4,1):
                zero_current_electric += derivative*real_pair(electric,electric)
        positive_gap_c2 = c2
        for r, current in equal:
            c2 += r**(N-4)*real_pair(current,current)
        assert c2 > positive_gap_c2 > 0
        assert correction > 0
        assert correction < 2*positive_gap_c2/t < 2*c2/t
        assert_zero(G-A-2*C-B)
        assert gram == sp.Matrix([[G,H,A+C], [H,G+correction,tau2], [A+C,tau2,A]])
        assert zero_current_electric > 0
        assert A*B-C**2 > 0
        assert gram.det() > 0
        numerator = G*tau2-H*(A+C)
        exact_right = (G*(G+correction)-H**2)*(A*B-C**2)
        bounded_right = (G*(G+2*c2/t)-H**2)*(A*B-C**2)
        assert_zero(exact_right-numerator**2-G*gram.det())
        assert numerator**2 < exact_right < bounded_right
        assert (B+C)**2 < G*B
        # Keeping the current-zero electric contribution changes the complete
        # source determinant, despite leaving the signed numerator unchanged.
        without = (A-zero_current_electric)*(B-zero_current_electric)
        without -= (C+zero_current_electric)**2
        assert_zero(A*B-C**2-without-G*zero_current_electric)
        assert without < A*B-C**2
        # Both gamma signs occur in the full columns; no eigenspace selected.
        assert gamma0*rows[0][2] != rows[0][2]
        assert gamma0*rows[0][2] != -rows[0][2]
        output.append({"N": N, "full_spinor_rows": len(rows),
                       "equal_gap_rows_retained_in_c2": len(equal),
                       "current_zero_electric_row_retained": True,
                       "complete_gram_and_signed_bound": True,
                       "one_sided_electric_row_cauchy_bound": True})
    return output


def main():
    print(json.dumps({
        "status": "passed",
        "scope": "finite exact algebra; no physical Haar integral or tuning certificate",
        "groups": {
            "polynomial_gram": scalar_identities(),
            "thermal_weights": exact_thermal_weights(),
            "complete_spinor_grams": full_spinor_fixtures(),
        }
    }, indent=2))


if __name__ == "__main__":
    main()
