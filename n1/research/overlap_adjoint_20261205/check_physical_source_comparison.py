"""Exact finite checks of complementary minors, chiral slopes and terminal constants."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import runpy

import sympy as sp


def main():
    packet = Path(__file__).parent
    pf = runpy.run_path(str(packet/'axial_continuation_check.py'))['pfaffian']
    matrices = runpy.run_path(str(packet/'verify_overlap.py'))['spin_matrices']
    gamma, chir, spinj = matrices()
    identity = sp.eye(8)
    charge = sp.kronecker_product(spinj.inv()*chir, sp.eye(2))
    x = sp.kronecker_product(gamma[3], sp.Matrix([[0, 1], [-1, 0]]))
    assert x*x == -identity and x.T*charge == charge*x
    parameter = sp.symbols('t')
    u = sp.Rational(7, 3)
    operator = (identity+u*x).inv()
    reference = pf(charge*operator)
    ratio = sp.factor(pf(charge*(operator+parameter*identity))/reference)
    assert sp.expand(ratio-((1+parameter)**2+u**2*parameter**2)**2) == 0
    assert ratio.diff(parameter).subs(parameter,0) == 4
    assert ratio.diff(parameter,2).subs(parameter,0) == 12+4*u*u

    # One Kramers pair in each of the two chiral spin sectors. This
    # compression omits complete original coordinates only as source rows.
    active = (0, 2, 4, 6)
    proj = sp.diag(*[int(j in active) for j in range(8)])
    assert proj.T*charge == charge*proj
    assert proj*operator != operator*proj
    for model in (operator, sp.diag(0,1,0,1,0,1,0,1), sp.diag(0,1,0,1,1,0,1,0)):
        assert (charge*model).T == -charge*model
        for t in (sp.Rational(1, 3), sp.Integer(1), sp.Integer(2)):
            matrix = charge*model
            squared_sum = 0
            for count in range(0,len(active)+1,2):
                for subset in combinations(active,count):
                    comp = [v for v in range(8) if v not in subset]
                    minor = pf(matrix.extract(comp,comp))
                    squared_sum += t**count * abs(minor)**2
            tilted = pf(charge*(model+t*proj))
            assert tilted >= 0 and squared_sum <= tilted**2
    for active_pair in [(0,2),(1,3),(4,6),(5,7)]:
        pair = sp.diag(*[int(j in active_pair) for j in range(8)])
        assert sp.expand(pf(charge*(operator+parameter*pair))-(1+parameter)*reference) == 0
    for depth in range(1,13):
        b = 3**depth
        contact = (1-F(1,b))/2
        assert F(1,3) <= contact < F(1,2)
        assert 1/(b*contact) == F(2,b-1)
    assert 12*32**4 == 12582912 and 960 < 31**2 and F(46,64) == F(23,32)
    print("Exact complementary minor bounds, four rank-two chiral slopes, quadratic obstruction and terminal constants passed.")


if __name__ == '__main__':
    main()
