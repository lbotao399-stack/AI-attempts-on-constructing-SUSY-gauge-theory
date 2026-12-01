"""Convex interpolation of all source moments through a singular root matrix."""
from fractions import Fraction
from itertools import combinations, product

import sympy as sp


def pfaffian(matrix, slots):
    if not slots:
        return sp.Integer(1)
    return sum((-1)**(j+1) * matrix[slots[0],slots[j]]
               * pfaffian(matrix, slots[1:j]+slots[j+1:]) for j in range(1,len(slots)))


def check_corners():
    pair = sp.Matrix([[0,1],[-1,0]])
    amplitudes = (sp.Integer(0), sp.Rational(1,3), sp.Rational(5,2))
    radius = sp.Integer(3)
    cross = sp.Matrix(6,4,[((3*i+2*j+i*j) % 5)-2 for i in range(6) for j in range(4)])/4
    source = sp.Matrix([[0,2,1,3],[-2,0,5,1],[-1,-5,0,-2],[-3,-1,2,0]])/6
    subsets = [slots for degree in (0,2,4) for slots in combinations(range(4),degree)]
    roots = tuple(range(6))

    def moments(values):
        root = sp.diag(*(value*pair for value in values))
        joint = root.row_join(cross).col_join((-cross.T).row_join(source))
        return root, sp.Matrix([pfaffian(joint, roots+tuple(6+i for i in slots))
                                for slots in subsets])

    root, expected = moments(amplitudes)
    assert root.det() == 0 and expected[0] == 0 and expected[-1] == -sp.Rational(165,256)
    result = sp.zeros(len(subsets),1)
    total_weight = 0
    for signs in product((-1,1), repeat=len(amplitudes)):
        root, vector = moments([sign*radius for sign in signs])
        effective = source + cross.T*root.inv()*cross
        assert vector == pfaffian(root,roots)*sp.Matrix([pfaffian(effective,s) for s in subsets])
        weight = sp.prod((1+sign*value/radius)/2 for sign,value in zip(signs,amplitudes))
        assert weight >= 0
        result += weight*vector
        total_weight += weight
    assert total_weight == 1 and result == expected
    print("All eight even source coefficients passed at all eight invertible corners and their singular mixture")


def check_constants():
    mass_cap = Fraction(1,2592)
    assert Fraction(13,310)-mass_cap > Fraction(1,25)
    assert Fraction(1,2)+Fraction(25,3)+Fraction(401,3)/(12-mass_cap) < 20
    assert 20 < Fraction(68,25)**3 and (1+Fraction(68,25)**2)**3 < Fraction(49,2)**2
    assert Fraction(2,7)*(12+mass_cap)*Fraction(49,2) < 85
    assert 6*(1+Fraction(16,11))+(Fraction(1,2)+Fraction(1,33))/27 < 15
    assert 15 < Fraction(5,2)**3 and (1+Fraction(5,2)**2)**3 < 20**2
    print("Fixed-stage and growing-depth rational bounds passed")


if __name__ == "__main__":
    check_corners()
    check_constants()
