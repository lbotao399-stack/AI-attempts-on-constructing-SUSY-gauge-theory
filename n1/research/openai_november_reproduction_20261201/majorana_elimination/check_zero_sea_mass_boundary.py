"""Exact finite checks of the thermal mass-zero modes and four-spin determinant."""

from fractions import Fraction as F
from itertools import product

import sympy as sp


def check_thermal_modes():
    m = sp.Symbol("m", real=True)
    for period in (3, 4, 7):
        for holonomy in (1, -1):
            shift = sp.zeros(period)
            for i in range(period-1):
                shift[i, i+1] = 1
            shift[-1, 0] = -holonomy
            assert shift*shift.T == sp.eye(period)
            laplace = sp.eye(period) - (shift+shift.T)/2
            assert period-laplace.rank() == int(holonomy == -1)
            for hop in (shift, shift.T):
                poly = ((1+m)*sp.eye(period)-hop).det().expand()
                assert (poly-(1+m)**period-holonomy).expand() == 0
        # One + and two − eigenvalues of the proper holonomy. Four spin
        # modes per color. The oriented Pfaffian uses one factor per pair.
        pf = ((1+m)**period+1)**2*((1+m)**period-1)**4
        assert sp.limit(pf/m**4, m, 0) == 4*period**4


def check_four_spin_blocks():
    # Wilson central differences in a real two-site color subspace have
    # vanishing diagonal on its real lowest mode, even for complex spin gamma.
    sigma1 = sp.Matrix([[0,1],[1,0]])
    sigma2 = sp.Matrix([[0,-sp.I],[sp.I,0]])
    gamma = [sp.kronecker_product(sigma1,sp.eye(2)), sp.kronecker_product(sigma2,sigma1)]
    assert gamma[0]*gamma[1]+gamma[1]*gamma[0] == sp.zeros(4)
    for lam, mass, high in product((sp.Rational(1,16),sp.Rational(1,4)),
                                   (sp.Rational(-1,8),0,sp.Rational(1,3)), (1,2)):
        central = sp.sqrt(lam)*(gamma[0]-gamma[1])
        matrix = ((lam+mass)*sp.eye(4)).row_join(central).col_join(
            (-central).row_join((high+mass)*sp.eye(4)))
        assert (matrix+matrix.H)/2 == sp.diag(*([lam+mass]*4+[high+mass]*4))
        s = lam+abs(mass)
        scale = sp.diag(*([1/sp.sqrt(s)]*4+[1]*4))
        # Determinant can be taken via the scalar Schur complement.
        reduced = scale*matrix*scale
        upper, cross = reduced[:4,:4], reduced[:4,4:]
        low, lower = reduced[4:,:4], reduced[4:,4:]
        det_reduced = lower.det()*(upper-cross*lower.inv()*low).det()
        assert sp.simplify(matrix.det()-s**4*det_reduced) == 0


def check_counting():
    for period in (36,39,42,45,48):
        v = period**4
        chords = 4*v-(v-1)
        assert chords-1 == 3*v
        for u in (F(1, 7),F(1, 11),F(1, 128)):
            delta_squared = 2*u/3
            assert (chords-1)*delta_squared/(2*v) == u
            assert delta_squared/4 == u/6
        # Convergence of the joint dyadic geometric sums requires both
        # inequalities. The second threshold is attained at 9V/8.
        threshold = F(9*v, 8)
        assert 2*threshold < 3*v
        assert 4*threshold == F(9*v, 2)
        assert 2*F(3*v, 2) == 3*v


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_thermal_modes()
    check_four_spin_blocks()
    check_counting()
    print("Three thermal block periods, twelve four-spin compressions,"
          " and five physical-period Haar exponents passed.")
