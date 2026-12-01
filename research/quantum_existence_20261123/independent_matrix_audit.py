"""Independent 2x2 matrix audit of the quaternion plaquette derivatives.

This verifies both reversed edges, all twelve single-plaquette force
components, and one nonzero second derivative by matrix Taylor multiplication.
It does not reuse the implementation's quaternion product or derivative code
to calculate the reference answers.
"""

from fractions import Fraction
import importlib.util
from pathlib import Path
import sympy as s


path = Path(__file__).resolve().with_name("compact_lattice.py")
spec = importlib.util.spec_from_file_location("audited_lattice", path)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


def rational(value):
    value = Fraction(value)
    return s.Rational(value.numerator, value.denominator)


def matrix(q):
    a, b, c, d = map(rational, q)
    return s.Matrix([[a-s.I*d, -c-s.I*b], [c-s.I*b, a+s.I*d]])


def generator(v):
    x, y, z = map(rational, v)
    return s.Matrix([[-s.I*z, -y-s.I*x], [y-s.I*x, s.I*z]]) / 2


def matrix_jet_reference(lattice, links, velocities, kappa):
    coefficients = [s.eye(2), s.zeros(2), s.zeros(2)]
    for edge, orientation in lattice.plaquettes[0]:
        u = matrix(links[edge])
        algebra = generator(velocities[edge])
        if orientation == 1:
            factor = [u, u*algebra, u*algebra*algebra/2]
        else:
            factor = [u.conjugate().T, -algebra*u.conjugate().T,
                      algebra*algebra*u.conjugate().T/2]
        coefficients = [sum((coefficients[j]*factor[degree-j]
                            for j in range(degree+1)), s.zeros(2))
                        for degree in range(3)]
    return tuple(s.simplify(-rational(kappa)*s.trace(coefficients[degree])/4)
                 for degree in range(3))


def main():
    lattice = module.CubicLattice(4)
    lattice.plaquettes = [lattice.plaquettes[0]]
    links = [module.ONE] * len(lattice.edges)
    controls = [(Fraction(3,5), Fraction(4,5), 0, 0),
                (Fraction(5,13), 0, Fraction(12,13), 0),
                (Fraction(7,25), 0, 0, Fraction(24,25)),
                (Fraction(1,2),)*4]
    for (edge, _), q in zip(lattice.plaquettes[0], controls):
        links[edge] = q
        u = matrix(q)
        assert (u*u.conjugate().T-s.eye(2)).applyfunc(s.simplify) == s.zeros(2)
        assert s.simplify(u.det()) == 1
    kappa = Fraction(1,16)
    force = lattice.gradient(links, kappa)
    values = []
    for edge, orientation in lattice.plaquettes[0]:
        for a in range(3):
            velocities = [(Fraction(0),)*3] * len(lattice.edges)
            velocities[edge] = tuple(Fraction(j==a) for j in range(3))
            reference = matrix_jet_reference(lattice, links, velocities, kappa)[1]
            assert reference == rational(force[edge][a])
            values.append(reference)
    assert any(value != 0 for value in values)
    print("Independent 2x2 matrix audit: all twelve non-Abelian plaquette force components agree.")
    print("Force components in oriented plaquette order:", values)

    velocities = [(Fraction(0),)*3] * len(lattice.edges)
    for (edge, _), value in zip(lattice.plaquettes[0],
                                [(1,2,-1),(-1,3,2),(2,-1,1),(-3,1,0)]):
        velocities[edge] = tuple(map(Fraction,value))
    reference = matrix_jet_reference(lattice, links, velocities, kappa)
    derivative = sum(force[edge][a]*velocities[edge][a]
                     for edge,_ in lattice.plaquettes[0] for a in range(3))
    second = lattice.geodesic_second_derivative(links, velocities, kappa)
    assert reference[1] == rational(derivative)
    assert 2*reference[2] == rational(second)
    assert second != 0
    print("Independent 2x2 matrix audit: W' =", reference[1], "; W'' =", 2*reference[2])
    print("Both inverse-link derivative signs and the mixed second-derivative factor two verified.")


if __name__ == "__main__":
    main()
