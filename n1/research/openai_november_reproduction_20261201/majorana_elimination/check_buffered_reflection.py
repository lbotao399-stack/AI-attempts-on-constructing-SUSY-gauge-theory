"""Exact spin/contact, antiperiodic lift and dyadic collar checks."""
from fractions import Fraction
from itertools import product
from math import prod

import sympy as sp


def check_spin():
    pauli = (sp.Matrix([[0,1],[1,0]]), sp.Matrix([[0,-sp.I],[sp.I,0]]), sp.diag(1,-1))
    gamma = (sp.kronecker_product(pauli[2],sp.eye(2)),) + tuple(
        sp.kronecker_product(pauli[0],matrix) for matrix in pauli)
    charge = gamma[2]
    for normal in gamma:
        reflection = -charge*normal
        assert reflection*charge.inv()*reflection.T == -charge.inv().conjugate()
        assert reflection.conjugate()*reflection == sp.eye(4)
        assert all(sum(entry != 0 for entry in reflection.row(i)) == 1 for i in range(4))
    print("All four reflected spin frames preserve the native contact with word reversal")


def seam(coordinate, extent):
    return -1 if (coordinate//extent) % 2 else 1


def check_lifts():
    checks = 0
    for ratio, coarse in product((3,5,9,15,27),(4,6,10)):
        fine = ratio*coarse
        for plane in range(1,coarse,2):
            for root in range(coarse):
                start = ratio*root
                start_sign = seam(ratio*plane-start, fine)
                assert start_sign == seam(plane-root,coarse)
                for offset in range(-ratio//2+1,ratio//2+1):
                    end = (start+offset) % fine
                    original = seam(start+offset,fine)
                    end_sign = seam(ratio*plane-end,fine)
                    image = (ratio*plane-start) % fine
                    assert (image-offset) % fine == (ratio*plane-end) % fine
                    assert seam(image-offset,fine) == start_sign*original*end_sign
                    checks += 1
    print(f"{checks} antiperiodic centered endpoints passed")


def check_doubling():
    for k, extra in product((1,2,3),(0,2,6)):
        patch_order = 4
        collar = 2*(patch_order+3)+2
        width = 2*collar+4
        extent = width*(2**k)+extra
        # Keep two adjacent endpoints in every axis to check an edge as well as a site.
        support = [{collar,collar+1} for _ in range(4)]
        costs = []
        doublings = 0
        for axis in range(4):
            length = width
            for step in range(k):
                assert min(support[axis]) >= collar
                assert max(support[axis]) < length-collar
                assert 2*length <= extent
                mirrored = {2*length-1-x for x in support[axis]}
                assert support[axis].isdisjoint(mirrored)
                if axis and step == 0:
                    costs.append(Fraction(1,2**doublings))
                support[axis] |= mirrored
                doublings += 1
                length *= 2
        r = Fraction(1,2**k)
        assert width <= extent*r < 2*width
        assert costs == [r**axis for axis in (1,2,3)]
        assert prod(map(len,support)) == 2**4*(2**k)**4
        for ratio in (3,5,9):
            assert ratio*(collar-patch_order-3) >= collar
    print("Joint endpoint collars, three seam exponents and all replica counts passed")


if __name__ == "__main__":
    check_spin()
    check_lifts()
    check_doubling()
