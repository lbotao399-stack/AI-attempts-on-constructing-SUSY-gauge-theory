"""Check the time-current tensor, spatial transforms and spin-resolved spectrum."""
from sympy import I, Matrix, Rational, diff, diag, exp, eye, kronecker_product, pi, simplify, symbols, zeros


def main():
    t, x, k = symbols("t x k", positive=True)
    energy = symbols("E", real=True)
    sigma_x = Matrix([[0, 1], [1, 0]])
    sigma_y = Matrix([[0, -I], [I, 0]])
    sigma_z = diag(1, -1)
    time = kronecker_product(sigma_z, eye(2))
    spatial = kronecker_product(sigma_y, sigma_x)
    radius_squared = t**2 + x**2
    slash = (t*time + x*spatial) / radius_squared**Rational(1, 2)
    time_column = time * (1-2*t**2/radius_squared) - spatial * 2*x*t/radius_squared
    projector = (1-2*t**2/radius_squared)*eye(4) - time*time_column/4
    reflected = -12*projector*slash*time / (pi**4*radius_squared**Rational(7, 2))
    radial = t/radius_squared**3
    scalar = -(diff(radial, x, 2) + 2*diff(radial, x)/x)/(2*pi**4)
    spatial_coefficient = diff(Rational(3, 2)/radius_squared**3 - 3*t**2/radius_squared**4, x)/pi**4
    assert (reflected - scalar*eye(4) - spatial_coefficient*spatial*time).applyfunc(simplify) == zeros(4)
    transform_squared = pi**2 * exp(-k*t)/t
    transform_cubed = -diff(transform_squared, t)/(4*t)
    transform_fourth = -diff(transform_cubed, t)/(6*t)
    energy_transform = -diff(exp(-k*t)/t, t)
    assert simplify(k**2*t*transform_cubed/(2*pi**4) - k**2*energy_transform/(8*pi**2)) == 0
    vector_transform = I*k*(Rational(3, 2)*transform_cubed - 3*t**2*transform_fourth)/pi**4
    assert simplify(vector_transform + I*k**3*exp(-k*t)/(8*pi**2*t)) == 0
    helicity = -I*k*spatial*time
    assert helicity.H == helicity and helicity**2 == k**2*eye(4)
    assert (energy*eye(4) + helicity).eigenvals() == {energy-k: 2, energy+k: 2}
    print("Reflected temporal tensor, scalar and vector Fourier transforms, and both spin multiplicities verified.")


if __name__ == "__main__":
    main()
