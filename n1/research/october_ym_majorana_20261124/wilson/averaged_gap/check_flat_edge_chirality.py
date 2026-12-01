"""Check the original flat Wilson edge and its chiral sensitivity in exact arithmetic."""

from fractions import Fraction
from itertools import combinations, product

import sympy as sp


def flat_blocks(mass):
    modes = ((1, 0), (0, 1), (-1, 0), (0, -1))
    a = b = c = Fraction(0)
    for momentum in product(modes, repeat=4):
        diagonal = mass + sum(1-h for h, _ in momentum)
        denominator = diagonal**2 + sum(s*s for _, s in momentum)
        cosine, sine = momentum[1]
        a += diagonal/denominator
        b += cosine*diagonal/denominator
        c += sine*sine/denominator
    a, b, c = (x/256 for x in (a, b, c))
    assert (4+mass)*a-4*(b-c) == 1
    assert 1/(mass+8) < a < 1/mass
    assert a > abs(b-c)
    return tuple(sp.Rational(x.numerator, x.denominator) for x in (a, b, c))


def check_derivatives(constants):
    a, b, c = constants
    pauli = (sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1))
    gamma = [sp.diag(1, 1, -1, -1)]
    gamma.extend(sp.BlockMatrix([[sp.zeros(2), sp.I*p], [-sp.I*p, sp.zeros(2)]])
                 .as_explicit() for p in pauli)
    g5 = sp.kronecker_product(gamma[0]*gamma[1]*gamma[2]*gamma[3], sp.eye(3))
    unit = sp.eye(12)

    def even(value):
        return (value + g5*value*g5)/2

    raw = [sp.Matrix(12, 12, lambda i, j: ((seed+2*i-3*j)**3
                     + sp.I*((i+2*j+seed)%7))) for seed in (3, 7)]
    odd = [x-even(x) for x in raw]
    generators = []
    for i, j in combinations(range(3), 2):
        matrix = sp.zeros(3)
        matrix[i, j], matrix[j, i] = 1, -1
        generators.append(matrix)
    assert sum((g*g.T for g in generators), sp.zeros(3)) == 2*sp.eye(3)
    count = 0
    for blade in gamma[1:]:
        spatial = sp.kronecker_product(blade, sp.eye(3))
        for generator in generators:
            rotation = sp.kronecker_product(sp.eye(4), generator)
            forward = -(unit-spatial)*rotation/2
            backward = (unit+spatial)*rotation/2
            for column in (0, 1):
                local = ((b*unit+c*spatial, a*unit) if column == 0
                         else (a*unit, b*unit-c*spatial))
                derivative = -even(odd[0]*forward*local[0]+odd[1]*backward*local[1])
                expected = -((b-c)*odd[column]+a*odd[1-column])*spatial*rotation/2
                assert (derivative-expected).applyfunc(sp.expand) == sp.zeros(12)
                count += 1
    return count


if __name__ == '__main__':
    constants = flat_blocks(Fraction(1, 2592))
    for mass in (Fraction(1, 7), Fraction(2)):
        flat_blocks(mass)
    print('Three exact 256-momentum flat Wilson recurrences and strict determinants')
    print('Exact spin-color link-derivative blocks:', check_derivatives(constants))
