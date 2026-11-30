"""Check the exact tilted Wilson form with noncommuting gauge shifts and open faces."""
from sympy import Matrix, Rational as Q, diag, eye, kronecker_product as kron, zeros


def check():
    # Two orthogonal Euclidean spin directions and two noncommuting real color rotations.
    gammas = (diag(1,-1), Matrix([[0,1],[1,0]]))
    rotations = (Matrix([[1,0,0],[0,0,-1],[0,1,0]]), Matrix([[0,0,1],[0,1,0],[-1,0,0]]))
    assert rotations[0]*rotations[1] != rotations[1]*rotations[0]
    assert all(u.T*u == eye(3) and u.det() == 1 for u in rotations)
    mass = Q(1,2592)
    for colors in (rotations, (rotations[0]*diag(1,1,0),rotations[1]), (eye(3),eye(3))):
        original = mass*eye(6)
        slack = zeros(6)
        lower = mass*eye(2)
        for gamma, shift, weight in zip(gammas, colors, (Q(8193,8192),Q(65537,65536)), strict=True):
            cosh, sinh = (weight+1/weight)/2, (weight-1/weight)/2
            original += eye(6) - (weight*kron(eye(2)+gamma,shift)
                                   +kron(eye(2)-gamma,shift.T)/weight)/2
            spin = cosh*eye(2)+sinh*gamma
            defect = eye(3)-(shift+shift.T)/2
            assert spin.is_positive_definite and defect.is_positive_semidefinite
            slack += kron(spin, defect)
            lower += eye(2)-spin
        assert (original+original.T)/2 == kron(lower,eye(3))+slack
        scalar = lower.trace()/2
        assert (lower-scalar*eye(2))**2 == -eye(2)*(lower-scalar*eye(2)).det()
        if colors == (eye(3),eye(3)):
            assert slack == zeros(6)
    print('Exact Wilson tilt identity passed on noncommuting, compressed and flat inputs.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable all exact checks')
    check()
