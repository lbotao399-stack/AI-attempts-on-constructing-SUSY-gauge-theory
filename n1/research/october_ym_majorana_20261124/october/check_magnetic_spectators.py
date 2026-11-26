"""Differentiate all three magnetic spectator contractions before restricting to the ray."""
from sympy import (
    Function, LeviCivita, Matrix, Rational, diff, eye, kronecker_product,
    simplify, sqrt, symbols, zeros,
)
from sympy.physics.matrices import msigma


def projected_columns():
    gamma = [kronecker_product(msigma(2), msigma(i)) for i in (1, 2, 3)]
    blade = [gamma[(i + 1) % 3] * gamma[(i + 2) % 3] for i in range(3)]
    position = symbols("x1 x2 x3", real=True)
    radius = symbols("r", positive=True)
    mass = symbols("tau", real=True)
    delta = Function("Delta")
    norm = sqrt(sum(x**2 for x in position))
    ray = dict(zip(position, [0, 0, radius], strict=True))
    slash = sum((x * matrix for x, matrix in zip(position, gamma, strict=True)), zeros(4))
    propagator = mass * delta(norm) * eye(4) - diff(delta(radius), radius).subs(radius, norm) * slash / norm
    gluino = propagator.subs(ray)
    derivatives = [diff(propagator, x).subs(ray) for x in position]
    on_shell = {diff(delta(radius), radius, 2): mass**2 * delta(radius) - 3 * diff(delta(radius), radius) / radius}
    columns = []
    for spectator in range(3):
        currents = [zeros(4), zeros(4), zeros(4)]
        barred = -blade[spectator]
        for plane in range(3):
            # Magnetic tensor in units of 1/pi^2. Restore the original ray factor by r^4.
            covariance = (2 * position[plane] * position[spectator] / norm**2 - int(plane == spectator)) / norm**4
            value = radius**4 * covariance.subs(ray)
            currents[2] += value * blade[plane] * gluino * barred
            for axis in range(3):
                derivative = radius**4 * diff(covariance, position[axis]).subs(ray)
                product = derivative * gluino + value * derivatives[axis]
                mixing = sum((LeviCivita(axis, j, plane) * gamma[j] for j in range(3)), zeros(4))
                currents[0] -= blade[plane] * gamma[axis] * product * barred
                currents[1] += mixing * product * barred
        matrix = Matrix([[(probe * current).trace() / 4 for current in currents]
                         for probe in (eye(4), gamma[2])]).subs(on_shell).applyfunc(simplify)
        columns.append(matrix)
    return columns, delta(radius), diff(delta(radius), radius), radius, mass


def check():
    columns, value, first, radius, mass = projected_columns()
    transverse = Matrix([
        [-mass**2 * value + 3 * first / radius,
         -mass**2 * value + 4 * first / radius, -mass * value],
        [mass * (2 * value / radius - first),
         mass * (2 * value / radius - first), -first],
    ])
    longitudinal = Matrix([
        [mass**2 * value - first / radius, 2 * first / radius, mass * value],
        [-mass * first, 0, -first],
    ])
    for actual, expected in zip(columns, [transverse, transverse, longitudinal], strict=True):
        assert (actual - expected).applyfunc(simplify) == zeros(2, 3)
    residual = Matrix([1, Rational(1, 2), -mass])
    assert (longitudinal * residual).applyfunc(simplify) == zeros(2, 1)
    assert simplify((transverse * residual)[0] - (5 * first / radius - mass**2 * value / 2)) == 0
    total = sum(columns, zeros(2, 3))
    # x is the dimensionless logarithmic radial derivative of the massive scalar kernel.
    x = symbols("x", positive=True)
    total = total.subs(first, -x * value / radius)
    denominator = 2 * (x - 1) * (mass * radius)**2 + 15 * x**2
    assert simplify(total[:, 1:].det() + 2 * value**2 * denominator / radius**3) == 0
    fitted_mass = 2 * mass * (x + 1) * ((mass * radius)**2 + 5 * x) / denominator
    mixing = -Rational(1, 2) + mass * radius**2 * fitted_mass / (2 * ((mass * radius)**2 + 5 * x))
    assert (total * Matrix([1, mixing, -fitted_mass])).applyfunc(simplify) == zeros(2, 1)
    assert diff(fitted_mass, mass).subs({mass: 0, x: 2}) == 1
    print("Three spectator matrices, the summed fit and the transverse residual passed.")


if __name__ == "__main__":
    check()
