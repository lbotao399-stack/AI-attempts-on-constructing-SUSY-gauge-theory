"""Exact Hodge identities, Ward spin signs, scale inequalities and time averaging."""

from fractions import Fraction
from itertools import combinations, product
import sympy as sp


def exterior():
    wedge = []
    for axis in range(4):
        bit = 1 << axis
        entries = {(s | bit, s): (-1)**((s % bit).bit_count())
                   for s in range(16) if not s & bit}
        wedge.append(sp.SparseMatrix(16, 16, entries))
    eye, zero = sp.SparseMatrix.eye(16), sp.SparseMatrix.zeros(16)
    for i, j in product(range(4), repeat=2):
        assert wedge[i]*wedge[j] + wedge[j]*wedge[i] == zero
        assert wedge[i]*wedge[j].T + wedge[j].T*wedge[i] == (eye if i == j else zero)
    for phases in ((1, -1, sp.I, -sp.I), (sp.I, 1, -1, 1), (-1, -1, -1, -1)):
        d = sum(((z-1)*w for z, w in zip(phases, wedge)), zero)
        laplace = sum(abs(z-1)**2 for z in phases)
        pi = (d*d.H/laplace).applyfunc(sp.expand)
        assert ((d+d.H)**2 - laplace*eye).applyfunc(sp.expand) == zero
        assert (pi**2-pi).applyfunc(sp.expand) == zero
        assert (d*pi).applyfunc(sp.expand) == zero
        assert (d.H*(pi-eye)).applyfunc(sp.expand) == zero


def ward_spin():
    i = sp.I
    pauli = (sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -i], [i, 0]]),
             sp.diag(1, -1))
    unit, zero = sp.eye(2), sp.zeros(2)
    gamma = [zero.row_join(unit).col_join(unit.row_join(zero))]
    gamma.extend(zero.row_join(-i*s).col_join((i*s).row_join(zero)) for s in pauli)
    charge = gamma[2]*gamma[0]
    lift = i*gamma[0]
    assert lift.T*charge*lift == charge and lift.det() == 1
    # Hessian of 1/(4 pi^2 |x|^2) at x=e0 in units of 1/(4 pi^2).
    hessian = (6, -2, -2, -2)
    totals = [sp.zeros(4), sp.zeros(4)]
    for mu, nu in combinations(range(4), 2):
        plane = gamma[mu]*gamma[nu]
        barred = charge.inv()*plane.T*charge
        covariance = -sp.Rational(hessian[mu]+hessian[nu], 4)
        assert barred == -plane
        gram = covariance*plane*gamma[0]*barred
        assert gram == gamma[0]
        totals[int(mu > 0)] += 3*gram/2
    assert totals == [9*gamma[0]/2, 9*gamma[0]/2]


def error_rates():
    # tau = delta logarithm; exponents are measured in delta (beta^(-1/2)).
    r = Fraction(1, 6)
    assert 4*r == 1-2*r
    # At the improved (delta log)^(-1/6) scale the equality cases gain the
    # logarithm, or have an adjustable small prefactor at a fixed multiple.
    assert 6*r == 1 and Fraction(3, 2)-8*r > 0
    assert 2-9*r > 0 and 6*r == 1
    for n in (80, 210):
        for ratio in (Fraction(9, 10), Fraction(1), Fraction(11, 10)):
            def reading(t):
                return ratio**t + ratio**(n-t)
            for lag in (8, 12):
                length = lag//4
                def average(t):
                    return sum(reading(t+j-i) for i, j in product(range(length), repeat=2))/length**2
                assert reading(lag) <= average(lag)
                assert average(lag+2*length) <= (
                    reading(lag)+Fraction(3*length, n//3-lag)*reading(n//3))
                slope = (reading(lag+1)-reading(lag-1))/2
                assert (reading(lag)-reading(lag-length))/length <= slope
                assert slope <= (reading(lag+length)-reading(lag))/length


if __name__ == "__main__":
    exterior()
    ward_spin()
    error_rates()
    print("PASS: four-axis Hodge symbols, six clover spin and covariance signs, "
          "Majorana parity, growing scales, average and slope inequalities")
