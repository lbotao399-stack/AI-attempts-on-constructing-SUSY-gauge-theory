"""Exact spin traces for the separated magnetic two-current subtraction."""
from sympy import LeviCivita, Matrix, Rational, eye, kronecker_product, symbols, zeros
from sympy.physics.matrices import msigma


def main():
    gamma = [kronecker_product(msigma(2), msigma(i)) for i in (1, 2, 3)]
    # Cyclic spatial blades F_23,F_31,F_12; the barred blade is minus itself.
    blades = [gamma[(i + 1) % 3] * gamma[(i + 2) % 3] for i in range(3)]
    identity = eye(4)
    d, first, second, mass, radius = symbols('d first second mass radius', real=True, nonzero=True)
    covariance = [0, 0, 1]  # One-color Maxwell covariance in units 1/(pi^2 r^4).
    propagator = mass * d * identity - gamma[2] * first
    results = [zeros(4), zeros(4), zeros(4)]
    for plane in range(3):
        results[2] += covariance[plane] * blades[plane] * propagator * -blades[2]
        for axis in range(3):
            differentiated_cov = (2*int(plane == axis) - 6*int(plane == 2 and axis == 2))/radius
            derivative = -gamma[axis] * first / radius
            if axis == 2:
                derivative += mass*first*identity - gamma[2]*(second-first/radius)
            differentiated_pair = differentiated_cov*propagator + covariance[plane]*derivative
            mixing = sum((LeviCivita(axis, j, plane)*gamma[j] for j in range(3)), zeros(4))
            results[0] += -blades[plane]*gamma[axis]*differentiated_pair*(-blades[2])
            results[1] += mixing*differentiated_pair*(-blades[2])
    result = Matrix([[((projection*entry).trace()/4).expand() for entry in results]
                     for projection in (identity, gamma[2])])
    expected = Matrix([[second+2*first/radius, 2*first/radius, mass*d],
                       [-mass*first, 0, -first]])
    assert result == expected
    on_shell = result.subs(second, mass**2*d-3*first/radius)
    assert (on_shell[:,0]+Rational(1,2)*on_shell[:,1]-mass*on_shell[:,2]).applyfunc(lambda z:z.expand()) == zeros(2,1)
    assert on_shell[:,(1,2)].det().expand() == -2*first**2/radius
    print('Full spatial magnetic S, T, chi: both Clifford projections passed.')
    print('Continuum mixed fit z=1/2, scaled mass=tau; determinant=-2 (Delta-prime)^2/r.')


if __name__ == '__main__':
    main()
