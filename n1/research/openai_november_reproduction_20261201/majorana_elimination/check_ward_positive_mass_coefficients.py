"""Exact ordered-source reconstruction from all scalar plane coefficients."""

from itertools import combinations
import sympy as sp

from check_sparse_wilson_majorana_endpoint import bordered, pfaffian


def check():
    pair = sp.Matrix([[0,1],[-1,0]])
    charge = sp.diag(pair,pair,pair,pair)
    gamma = sp.diag(1,1,1,1,-1,-1,-1,-1)
    matrix = sp.diag(1,1,1,1,2,2,3,3)
    matrix[:2,2:4] = sp.eye(2)
    matrix[2:4,:2] = sp.eye(2)
    mixed = sp.diag(1,-1)
    matrix[:2,4:6] = mixed
    matrix[4:6,:2] = -mixed
    precision = charge*matrix
    assert precision.T == -precision and matrix.H == gamma*matrix*gamma
    assert (matrix + matrix.H).is_positive_semidefinite
    assert matrix.H*matrix != matrix*matrix.H
    rows = sp.Matrix([[1,0,sp.I,0,1,0,0,0],[0,1,0,1,0,1+sp.I,0,1]])
    masses = (sp.I,1-sp.I,sp.Rational(-1,2),-sp.I/3)
    diagonal = sp.diag(*(v for v in masses for _ in range(2)))
    scalar = source = 0
    vanished = 0
    for degree in range(5):
        for selected in combinations(range(4), degree):
            kept = [i for i in range(8) if i//2 not in selected]
            sub = precision.extract(kept,kept)
            weight = sp.prod(masses[i] for i in selected)
            vacuum = pfaffian(sub)
            assert vacuum >= 0
            vanished += int(vacuum==0)
            scalar += weight*vacuum
            subrows = rows.extract(range(2),kept)
            source += weight*pfaffian(bordered(sub,subrows.T,sp.zeros(2)))
    direct = precision + charge*diagonal
    assert vanished > 0
    assert sp.expand(scalar-pfaffian(direct)) == 0
    assert sp.expand(source-pfaffian(bordered(direct,rows.T,sp.zeros(2)))) == 0

    # Compare the whole generating norm on the boundary of the scalar disk.
    for z in (sp.I, sp.Integer(1)):
        precision_z = charge*(matrix+z*sp.eye(8))
        value = 0
        for size in range(0,9,2):
            for idx in combinations(range(8),size):
                minor = pfaffian(precision_z.extract(idx,idx))
                value += 2**((8-size)//2)*(minor*sp.conjugate(minor)).expand()
        assert value > 0
        assert value**2 == (precision_z.H*precision_z + 2*sp.eye(8)).det().expand()
        if z == sp.I:
            complex_value = value
        else:
            assert complex_value <= value

    # Enumerate the conditional law using only the current reference matrix.
    b = sp.Integer(2)

    def distribution(skew, slots, undecided):
        if not undecided:
            return {frozenset(): sp.Integer(1)}
        plane, *tail = undecided
        first = 2 * slots.index(plane)
        second = first + 1
        probability = sp.cancel(b * skew.inv()[second, first])
        assert 0 <= probability <= 1
        law = {}
        if probability:
            kept = [j for j in range(skew.rows) if j not in (first, second)]
            remaining = [label for label in slots if label != plane]
            for subset, weight in distribution(skew.extract(kept, kept), remaining, tail).items():
                law[subset | {plane}] = probability * weight
        if probability < 1:
            absent = skew.copy()
            absent[first, second] -= b
            absent[second, first] += b
            for subset, weight in distribution(absent, slots, tail).items():
                law[subset] = (1 - probability) * weight
        return law

    donor = precision + b * charge
    support = list(range(4))
    reference = pfaffian(donor)
    law = distribution(donor, support, support)
    assert sum(law.values()) == 1
    assert law == distribution(donor, support, support[::-1])
    for degree in range(5):
        for marked_tuple in combinations(support, degree):
            marked = set(marked_tuple)
            kept = [j for j in range(8) if j // 2 not in marked]
            derivative = sum(weight * sp.prod(masses[j] / b for j in selected - marked)
                             for selected, weight in law.items() if marked <= selected)
            assert sp.expand(reference * derivative / b**degree
                             - pfaffian(direct.extract(kept, kept))) == 0

    # A non-independent pair law with a target of zero Pfaffian.
    test_dirac = sp.zeros(4)
    test_dirac[:2, 2:] = mixed
    test_dirac[2:, :2] = -mixed
    test_dirac[2:, 2:] = 2 * sp.eye(2)
    test_charge = sp.diag(pair, pair)
    b = sp.Integer(1)
    two_planes = [0, 1]
    two_law = distribution(test_charge * (test_dirac + sp.eye(4)), two_planes, two_planes)
    quarter = sp.Rational(1, 4)
    assert two_law == {frozenset(): quarter, frozenset({0}): 2 * quarter,
                       frozenset(two_planes): quarter}
    assert sum((-1)**len(subset) * weight for subset, weight in two_law.items()) == 0
    assert pfaffian(test_charge * (test_dirac - sp.eye(4))) == 0

    weights = (-25,48,-36,16,-3)
    for degree in range(5):
        value = sum(w*(sp.Rational(i,4)*b)**degree for i,w in enumerate(weights))/(3*b)
        assert value == int(degree==1)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
    print('All 16 sectors, 16 marked derivatives, both orders, and the zero parity passed.')
