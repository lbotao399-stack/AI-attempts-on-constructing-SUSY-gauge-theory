"""Exact full free time cell, mass derivatives, and resolvent/covariance identities."""

import sympy as sp


def main():
    m, z = sp.symbols('m z')
    ones = sp.ones(3, 1)
    shift = sp.Matrix([[0, 1, 0], [0, 0, 1], [z, 0, 0]])
    lift = (1 + m)*sp.eye(3) - shift + ones*ones.T/3
    spin = sp.factor(3 - (ones.T*lift.inv()*ones)[0])
    expected = 9*((1 + m)**3-z)/(3*m**3+12*m**2+(17+z)*m+9)
    assert sp.cancel(spin-expected) == 0
    scalar = (spin+spin.subs(z, 1/z))/2
    assert sp.cancel(scalar.subs(m, 0) - (1-(z+1/z)/2)) == 0
    assert sp.cancel(spin.subs(z, 1)-3*m/(1+m)) == 0
    assert sp.cancel(sp.diff(spin, m).subs(m, 0)-(z*z+16*z+10)/9) == 0
    assert 9*(sp.Rational(7,8)+sp.Rational(2*4*19,64)+sp.Rational(3*25,64)
              +sp.Rational(6*19**2,512)) < 90
    # Normalized determinant weights for two noncommuting 2x2 lifts.
    # Doubling in a Majorana spin pair gives determinant from Pfaffian.
    lifts = [sp.Matrix([[m+3, 1], [-1, m+2]]),
             sp.Matrix([[m+2, -2], [2, m+4]])]
    weights = [a.det() for a in lifts]
    inverses = [a.inv() for a in lifts]
    vacuum = sum(weights)

    def average(matrices):
        return sum((w*a for w, a in zip(weights, matrices)), sp.zeros(2))/vacuum

    mean = average(inverses)
    log_derivative = [a.trace() for a in inverses]
    covariance = average([a*d for a, d in zip(inverses, log_derivative)]) - (
        mean*sum(w*d for w, d in zip(weights, log_derivative))/vacuum)
    residual = sp.diff(mean,m)+average([a*a for a in inverses])-covariance
    assert residual.applyfunc(sp.cancel) == sp.zeros(2)
    delta = lifts[1]-lifts[0]
    g0, g = inverses
    assert (g-g0+g0*delta*g0-g0*delta*g*delta*g0).applyfunc(sp.cancel) == sp.zeros(2)
    print('PASS: exact free 3-time-cell Bloch symbol, scalar Wilson offset, '
          'mass slopes, quotient constants, and normalized full mass insertion.')


if __name__ == '__main__':
    main()
