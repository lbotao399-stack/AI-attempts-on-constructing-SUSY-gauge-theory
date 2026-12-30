"""Algebra for the magnetic patch argument. No sampling or spectral surrogate."""
from fractions import Fraction as Q
from itertools import product
import sympy as sy


def cell_phase(n, x, y, a, d):
    # Units of pi/n^2 in the represented line, signed by d.
    x, y = x % n, y % n
    if a == 0:
        return -2*d*n*y if x == n-1 else 0
    return 2*d*x


def phase_checks():
    faces = steps = 0
    for n in (32, 96):
        for d in (-1, 1):
            def h(x, y, a):
                return cell_phase(n, x, y, a, d)
            for x, y in product(range(n), repeat=2):
                curl = h(x, y, 0) + h(x+1, y, 1) - h(x, y+1, 0) - h(x, y, 1)
                assert curl == 2*d*(1 - n*n*int(x == y == n-1))
                assert (curl // 2 - d) % (n*n) == 0
                # Corrected fundamental sign at the double wrap.
                assert (curl // 2 + n*n*int(x == y == n-1)-d) % (2*n*n) == 0
                faces += 1
            # On an unwrapped square spanning cell seams the represented
            # difference from the linear potential is a site gradient.
            # Source and target can have distinct fundamental lifts.
            z = n//3
            def site(x, y):
                return (2*d*(z - (x//n)*n)*y) % (2*n*n)
            for x, y in product(range(-n, 2*n+1), range(-3, n+5)):
                for a in (0, 1):
                    g = site(x+(a == 0), y+a)-site(x, y)
                    target = 2*d*(x-z)*a
                    assert (h(x, y, a)-target-g) % (2*n*n) == 0
                    steps += 1
    # Each signed translation by a cell raised to N/n gives -I.
    # Each of four Bloch phases below is represented in turns.
    tests = 0
    for q in (1, 3, 9):
        chars = [Q(2*j+1, 2*q) for j in range(q)]
        for phases in product(chars, repeat=4):
            assert all((q*x)%1 == Q(1, 2) for x in phases)
            for sign in (1, -1):
                shifts = tuple(sign*(x-Q(1,2)) for x in phases)
                # Retwist one charge at a time relative to the four AP cuts.
                assert all((Q(1,2)+sign*y-x)%1 == 0 for x, y in zip(phases, shifts))
            tests += 1
    print('corrected cell faces', faces, 'seam-gradient steps', steps,
          'four-AP characters', tests)


def cofactor_checks():
    # Quaternion-real examples in doubled complex coordinates, with
    # indefinite Hermitian complement and noncommuting fixed projections.
    v = sy.symbols('v')
    checks = 0
    for r, extra, tilt in product((2, 3), (0, 1), (0, 1, 2)):
        n = r+3
        eye = sy.eye(n)
        z = sy.Matrix([i+1 for i in range(n)])
        rot = eye-2*z*z.T/z.dot(z)
        assert rot.T*rot == eye
        diag = [0]*(r+extra)+[sy.Rational((-1)**i, i+2) for i in range(3-extra)]
        U = rot if tilt else eye
        H = U*sy.diag(*diag)*U.T
        E = (rot if tilt == 2 else eye)[:,1:3]
        E = E*E.T
        P = eye[:,:r]*eye[:,:r].T
        assert P*P == P and E*E == E
        assert tilt != 2 or P*E != E*P
        def f(T):
            # Degree at most n. Interpolate on a full integer grid.
            return sy.interpolate([(j, (H+j*T).det()) for j in range(n+1)], v).expand()
        test = (f(P+E)**2 - f(P)**2).expand().coeff(v, 2*r)
        if extra:
            assert test == 0
        else:
            Z = U[:,:r]
            A = Z.T*P*Z
            B = Z.T*E*Z
            factor = sy.prod(diag[r:])**2
            assert test == factor*((A+B).det()**2 - A.det()**2)
            assert 0 <= test <= factor * 2**(2*r-1) * 2*B.trace()
            if not tilt:
                assert test >= factor*2*B.trace()
        checks += 1
    # Rank loss in the fixed test frame can make the detector vanish.
    H = sy.diag(0, 0, 1, -1)
    P = sy.diag(0, 0, 1, 1)
    E = sy.diag(1, 0, 0, 0)
    assert f(P+E) == f(P) == 0 and E[0,0] == 1
    print('cofactor tests', checks, 'plus singular-frame false negative')


def trace_checks():
    tests = 0
    I = sy.eye(5)
    C = sy.diag(1, 1, 1, 0, 0)
    for i,j in product(range(1, 7), repeat=2):
        u = sy.Matrix([i, 2, j, 1, 3])
        v = sy.Matrix([1, j, 3, i, 1])
        P = u*u.T/u.dot(u)
        S = I-v*v.T/v.dot(v)
        p, a = (C*P).trace(), (C*S).trace()
        q = (C*S*P*C).trace()
        err = abs(((I-S)*P*C).trace())
        assert q*q <= p*a and p <= q+err
        if 2*err <= p:
            assert p <= 4*a
        assert P*C != C*P and C*S != S*C and S*P != P*S
        tests += 1
    assert Q(4,3)-Q(1,4)>1 and Q(4,3)-Q(1,2)<1
    assert 4-4*Q(1,4) == 3 and Q(1,5)-Q(5,2)<-2
    assert Q(7,2)<4 and Q(3)+Q(16,3)/10**5<4
    print('noncommuting spatial traces', tests, 'exact patch exponents OK')


if __name__ == '__main__':
    phase_checks()
    cofactor_checks()
    trace_checks()
