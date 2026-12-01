"""Exact checks of the finite identities used in the two mass conditions."""

from itertools import product

import sympy as sp


def shift(period, twist):
    result = sp.zeros(period)
    for site in range(period - 1):
        result[site, site + 1] = 1
    result[period - 1, 0] = twist
    return result


def central_correlator():
    for period in range(3, 11):
        forward = shift(period, -1)
        identity = sp.eye(period)
        assert forward**period == -identity
        for mass in (sp.Rational(-1, 5), 0, sp.Rational(1, 9)):
            propagator = ((1 + mass) * identity - forward).inv()
            for separation in range(1, (period + 1) // 2):
                scalar = (propagator + propagator.T)[0, separation] / 2
                power = sp.Integer(1) + mass
                expected = (power**(period - separation - 1) - power**(separation - 1))
                assert scalar == expected / (2 * (power**period + 1))
                if mass == 0:
                    derivative = -(propagator**2 + (propagator.T)**2) / 2
                    assert derivative[0, separation] == sp.Rational(period - 2 * separation, 4)


def twisted_kernel():
    spatial_cosines = sp.symbols("c1:4", real=True)
    spatial_diagonal = 1 + sum(1 - cosine for cosine in spatial_cosines)
    sine_squared = sum(1 - cosine**2 for cosine in spatial_cosines)
    positive_terms = (spatial_diagonal - 1)**2 + sum((1 - c)**2 for c in spatial_cosines)
    assert sp.expand(spatial_diagonal**2 - 1 - sine_squared - positive_terms) == 0
    temporal_cosine = sp.Symbol("q")
    denominator = spatial_diagonal**2 + 1 + sine_squared - 2 * spatial_diagonal * temporal_cosine
    assert sp.expand(2 * spatial_diagonal * (spatial_diagonal - temporal_cosine)
                     - denominator - positive_terms) == 0

    decay = sp.Rational(2, 3)
    for period in (3, 4, 5, 6):
        for phase in (sp.Integer(-1), sp.Integer(1), (3 + 4 * sp.I) / 5):
            forward = shift(period, phase)
            laplacian = (decay + 1 / decay) * sp.eye(period) - forward - forward.H
            covariance = laplacian.inv()
            for separation in range(1, (period + 1) // 2):
                direct = sp.re(covariance[0, separation]) * (1 / decay - decay)
                near = decay**separation
                far = decay**(period - separation)
                winding = decay**period
                lower = (near - far) * (1 + winding)
                numerator = near - far * winding + sp.re(phase) * (far - near * winding)
                assert numerator >= lower > 0
                assert direct == numerator / (1 - 2 * winding * sp.re(phase) + winding**2)


def residue():
    coordinates = sp.Matrix(sp.symbols("x:3", real=True))
    radial_squared = 1 + coordinates.dot(coordinates)
    cone = radial_squared * sp.eye(3) - coordinates * coordinates.T
    assert sp.expand(cone.det() - radial_squared**2) == 0
    face = sp.Matrix([1, *coordinates]) / sp.sqrt(radial_squared)
    differential = face.jacobian(coordinates)
    gram = (differential.T * differential).applyfunc(sp.factor)
    assert sp.factor(gram.det() - radial_squared**-4) == 0

    volume, dimension, spectrum = sp.symbols("V d spectrum", positive=True)
    per_center = 4 * (4 * sp.pi) / 2 * (sp.pi**2 / 4) * (2 * sp.pi / volume)**3
    rooted = (16 * sp.pi**2)**(-3 * volume - 1) * volume**sp.Rational(9, 2)
    rooted *= spectrum**sp.Rational(3, 2)
    gaussian = (2 * sp.pi)**(dimension / 2) * spectrum**sp.Rational(-9, 2)
    regular = (2 * sp.pi)**((dimension + 6) / 2) * (16 * sp.pi**2)**(-3 * volume)
    regular *= sp.sqrt(volume) / (8 * sp.pi)
    assert sp.simplify(16 * per_center * rooted * gaussian / regular
                       - 16 * sp.pi**2 * volume * spectrum**-3) == 0


def color_projection():
    # Nonconstant Cartan links with nonzero plaquettes on a three-period torus.
    axis = sp.Matrix([0, 0, 1])
    rotation = sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])
    generators = [sp.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])
                  for x, y, z in sp.eye(3).columnspace()]
    for element in [rotation**i for i in range(4)]:
        assert element * axis == axis
        for generator in generators:
            assert (axis.T * element * generator * axis)[0] == 0

    sites = tuple(product(range(3), repeat=4))
    def link(site, direction):
        return rotation**site[1] if direction == 0 else sp.eye(3)

    def neighbor(site, direction):
        result = list(site)
        result[direction] = (result[direction] + 1) % 3
        return tuple(result)

    origin = (0, 0, 0, 0)
    loop = link(origin, 0) * link(neighbor(origin, 0), 1)
    loop *= link(neighbor(origin, 1), 0).T * link(origin, 1).T
    assert loop != sp.eye(3)
    for site, direction in product(sites, range(4)):
        # Exact neutral forward and backward hopping entries, including the seam.
        seam = -1 if direction == 0 and site[0] == 2 else 1
        element = seam * link(site, direction)
        assert element * axis == element.T * axis == seam * axis



def local_plaquette():
    # The three-period spatial Fourier grid has rational cosines.
    period = 3
    identity = sp.eye(period)
    boson = shift(period, 1)
    fermion = shift(period, -1)
    magnetic = sp.S.Zero
    free = sp.S.Zero
    for momentum in product(range(period), repeat=3):
        cosines = [sp.S.One if value == 0 else -sp.Rational(1, 2) for value in momentum]
        spatial_laplacian = sum(2 - 2 * value for value in cosines)
        if spatial_laplacian:
            magnetic_green = ((spatial_laplacian + 2) * identity - boson - boson.T).inv()
            magnetic += (4 - 2 * cosines[0] - 2 * cosines[1]) * magnetic_green[0, 1]
        diagonal = 1 + spatial_laplacian / 2
        sine_squared = sum(1 - c**2 for c in cosines)
        hopping = fermion + fermion.T
        spin_green = ((diagonal**2 + 1 + sine_squared) * identity - diagonal * hopping).inv()
        free += ((diagonal * identity - hopping / 2) * spin_green)[0, 1]
    magnetic = (sp.Rational(1, period**4) + 3 * magnetic / period**3) / 4
    free /= period**3
    assert magnetic == sp.Rational(19, 324)
    assert free == sp.Rational(2466201, 136929793)
    assert magnetic * free == sp.Rational(15619273, 14788417644)

    # The mass on the N^-4 scale competes with the fourth spatial derivative.
    inverse_period, mass_scale = sp.symbols("t z")
    spatial_momentum = (2, -3, 4)
    defects = [1 - sp.cos(x * inverse_period) for x in spatial_momentum]
    wilson = 1 + mass_scale * inverse_period**4 + sum(defects)
    residue = wilson**2 - 1 - sum(sp.sin(x * inverse_period)**2 for x in spatial_momentum)
    fourth_order = sp.diff(residue, inverse_period, 4).subs(inverse_period, 0) / 24
    expected = sum(x**2 for x in spatial_momentum)**2 + sum(x**4 for x in spatial_momentum)
    assert sp.expand(fourth_order - sp.Rational(expected, 4) - 2 * mass_scale) == 0


if __name__ == "__main__":
    central_correlator()
    twisted_kernel()
    residue()
    color_projection()
    local_plaquette()
    print("Exact thermal inverses, twisted scalar kernels, central residue, color projection and local plaquette checks passed.")
