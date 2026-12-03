"""Exact matrix and finite-volume checks for the local and sharp lifts."""
from fractions import Fraction
from itertools import combinations
from math import factorial

from sympy import Matrix, Rational, diag, eye, simplify, sqrt, zeros


def join_blocks(topleft, topright, bottomleft, bottomright):
    return topleft.row_join(topright).col_join(bottomleft.row_join(bottomright))


def bordered_identity():
    mass = Rational(2, 3)
    retained = eye(3)[:, :2]
    projection = retained * retained.T
    # Real part of the lift is >= mass I, including nonsymmetric hopping.
    for lift in (Matrix([[2,1,0],[-1,3,2],[0,-2,2]]), 2*mass*eye(3)):
        original = lift - 2*mass*projection
        cayley = eye(3) - 2*mass*lift.inv()
        assert (eye(3)-cayley.T*cayley).is_positive_semidefinite
        for k in range(1, 4):
            for left in combinations(range(3), k):
                for right in combinations(range(3), k):
                    x, y = eye(3)[:, list(left)], eye(3)[:, list(right)]
                    bordered = join_blocks(original, x, y.T, zeros(k))
                    recovery = eye(3) - cayley
                    reduced = join_blocks(retained.T*cayley*retained,
                                          -retained.T*recovery*x,
                                          -y.T*recovery*retained,
                                          -y.T*recovery*x)
                    assert (2*mass)**k*bordered.det() == lift.det()*reduced.det()


def cosine_sine_and_sharpness():
    for c, s in [(Rational(3,5), Rational(4,5)),
                 (Rational(5,13), Rational(12,13))]:
        rotation = Matrix([[c,-s],[s,c]])
        lift = 2*(eye(2)-rotation).inv()
        original = lift-2*diag(1,0)
        second = Matrix([[1,s],[-s,-1]])/c
        assert 2*original.inv() == diag(-1,1)+second
        assert sorted(second.singular_values()) == sorted([(1+s)/c,(1-s)/c])
    h = sqrt(2)-1
    lift = Matrix([[1,h],[-h,1]])
    original = lift-2*diag(1,0)
    gram = original.T*original
    for value in (1-h, 1+h):
        assert simplify((gram-value**2*eye(2)).det()) == 0
    assert simplify(lift.det()/(1+h)-2/(1+sqrt(2))) == 0
    charge = join_blocks(zeros(2),eye(2),-eye(2),zeros(2))
    chirality = diag(1,-1,1,-1)
    for matrix in (lift, original):
        doubled = diag(matrix, matrix.T)
        assert charge*doubled == -(charge*doubled).T
        assert chirality*doubled*chirality == doubled.T


def fast_schur():
    # Charge pairing doubles a nonsymmetric Dirac block. The field and
    # retained projection need not commute; the fast square stays positive.
    fast = Matrix([[3,1],[-1,2]])
    outgoing, incoming = Matrix([[2],[1]]), Matrix([[-1,1]])
    for slow in (Matrix([[1]]), incoming*fast.inv()*outgoing):
        original = join_blocks(fast,outgoing,incoming,slow)
        schur = slow - incoming*fast.inv()*outgoing
        assert fast.det() > 0 and original.det() == fast.det()*schur.det()
    assert original.det() == 0


def finite_period():
    q = Fraction
    n, inverse_mass, count = 36, 2592, 2560
    volume = n**4
    # Series and elementary rational majorants for the free lattice heat trace.
    assert sum(q(4**j, factorial(j)) for j in range(9)) > 50
    assert 1+q(2,49)+q(17,50**81) < q(21,20)
    for dimension in (3,4):
        assert 4*q(21,20)**dimension < 5
    assert 12*volume == 20_155_392
    assert q(2593,2591)**(2*n*4) < q(5,4)
    bound = 4*(2304*n**3)**2*2*inverse_mass**2*q(5,4)**2
    bound *= q(9*volume,12000*count)**count
    assert bound < q(1,2**2500)


if __name__ == '__main__':
    bordered_identity()
    cosine_sine_and_sharpness()
    fast_schur()
    finite_period()
    print('Bordered minors, sharp paired example, singular Schur and period-36 budgets passed.')
