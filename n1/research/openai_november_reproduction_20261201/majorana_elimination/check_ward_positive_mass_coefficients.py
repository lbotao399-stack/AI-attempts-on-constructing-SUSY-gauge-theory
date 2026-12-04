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


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
    print('All 16 scalar sectors and the complex ordered insertion reconstructed exactly.')
