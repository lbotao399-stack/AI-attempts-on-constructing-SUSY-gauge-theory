"""Exact finite-dimensional controls for quantum Ward-error estimates.

These are algebraic counterexamples and sign checks, not simulations of SYM.
The two integrated Grassmann variables have the fixed orientation
integral(barpsi * psi) = -1, so integral(exp(-m*barpsi*psi)) = m > 0.
The unintegrated odd parameter xi is always written on the right.
"""

from math import factorial

from sympy import (
    Poly, Rational, cos, diff, integrate, limit, pi, simplify, sin,
    sqrt, symbols,
)


x, m, epsilon, t = symbols("x m epsilon t", positive=True)


class Exterior:
    """Three-generator exterior algebra with commuting SymPy coefficients."""

    def __init__(self, terms=None):
        self.terms = {
            mask: simplify(value)
            for mask, value in (terms or {}).items()
            if simplify(value) != 0
        }

    @staticmethod
    def scalar(value):
        return Exterior({0: value})

    @staticmethod
    def generator(index):
        return Exterior({1 << index: 1})

    def __add__(self, other):
        if not isinstance(other, Exterior):
            other = Exterior.scalar(other)
        result = dict(self.terms)
        for mask, value in other.terms.items():
            result[mask] = result.get(mask, 0) + value
        return Exterior(result)

    __radd__ = __add__

    def __neg__(self):
        return Exterior({mask: -value for mask, value in self.terms.items()})

    def __sub__(self, other):
        return self + (-other if isinstance(other, Exterior) else -other)

    def __rsub__(self, other):
        return Exterior.scalar(other) - self

    def __mul__(self, other):
        if not isinstance(other, Exterior):
            other = Exterior.scalar(other)
        result = {}
        for left, a in self.terms.items():
            for right, b in other.terms.items():
                if left & right:
                    continue
                crossings = sum(
                    (right & ((1 << index) - 1)).bit_count()
                    for index in range(3) if left & (1 << index)
                )
                mask = left | right
                result[mask] = result.get(mask, 0) + (-1) ** crossings * a * b
        return Exterior(result)

    __rmul__ = __mul__

    def derivative(self, variable):
        return Exterior({mask: diff(value, variable) for mask, value in self.terms.items()})

    def left_derivative(self, index):
        result = {}
        bit = 1 << index
        for mask, value in self.terms.items():
            if mask & bit:
                sign = (-1) ** (mask & (bit - 1)).bit_count()
                result[mask ^ bit] = sign * value
        return Exterior(result)

    def substitute(self, *args):
        return Exterior({mask: value.subs(*args) for mask, value in self.terms.items()})

    def coefficient(self, mask):
        return self.terms.get(mask, 0)


one = Exterior.scalar(1)
barpsi = Exterior.generator(0)
psi = Exterior.generator(1)
xi = Exterior.generator(2)


def equal(left, right):
    if not isinstance(left, Exterior):
        left = Exterior.scalar(left)
    if not isinstance(right, Exterior):
        right = Exterior.scalar(right)
    assert not (left - right).terms, (left - right).terms


def berezin(polynomial):
    # The only surviving masks contain both integrated generators.
    return Exterior({mask ^ 3: -value for mask, value in polynomial.terms.items() if mask & 3 == 3})


def vary(polynomial, dx, dbarpsi, dpsi):
    return (
        dx * polynomial.derivative(x)
        + dbarpsi * polynomial.left_derivative(0)
        + dpsi * polynomial.left_derivative(1)
    )


def divergence(dx, dbarpsi, dpsi):
    return dx.derivative(x) - dbarpsi.left_derivative(0) - dpsi.left_derivative(1)


def gaussian_integral(polynomial, stiffness):
    result = {}
    for mask, value in polynomial.terms.items():
        integral_value = 0
        for (degree,), coefficient in Poly(value, x).terms():
            if degree % 2 == 0:
                half = degree // 2
                moment = Rational(factorial(degree), 2 ** half * factorial(half)) / stiffness ** half
                integral_value += coefficient * moment
        result[mask] = sqrt(2 * pi / stiffness) * integral_value
    return Exterior(result)


def normalized_gaussian(polynomial, stiffness):
    fermion_weight = one - m * barpsi * psi
    numerator = gaussian_integral(berezin(polynomial * fermion_weight), stiffness)
    denominator = m * sqrt(2 * pi / stiffness)
    return Exterior({mask: value / denominator for mask, value in numerator.terms.items()})


def berezinian_sign_control():
    # psi -> (1+t) psi has infinitesimal Berezinian -t.
    action = m * barpsi * psi
    dx, dbarpsi, dpsi = Exterior(), Exterior(), t * psi
    jacobian = divergence(dx, dbarpsi, dpsi)
    equal(jacobian, -t)
    delta_action = vary(action, dx, dbarpsi, dpsi)
    weight = one - action
    equal(berezin((delta_action - jacobian) * weight), 0)
    wrong_sign = berezin((delta_action + jacobian) * weight)
    equal(wrong_sign, -2 * m * t)
    print("Berezinian sign: exact O=1 Ward identity; reversed fermion sign gives -2*m*t.")


def vanishing_denominator_control():
    action = m * barpsi * psi
    weight = one - action
    dx, dbarpsi, dpsi = Exterior(), xi, Exterior()
    equal(berezin(weight), m)
    equal(divergence(dx, dbarpsi, dpsi), 0)
    delta_action = vary(action, dx, dbarpsi, dpsi)
    equal(delta_action, -m * psi * xi)
    equal(berezin(vary(barpsi, dx, dbarpsi, dpsi) * weight), m * xi)
    equal(berezin(barpsi * delta_action * weight), m * xi)
    print("Small coefficient m, partition Z=m>0: normalized Ward coefficient remains 1.")


def supersymmetric_gaussian_amplification():
    stiffness = m ** 2 + epsilon
    action = Exterior.scalar(stiffness * x ** 2 / 2) + m * barpsi * psi
    observable = x * barpsi
    dx, dbarpsi, dpsi = psi * xi, m * x * xi, Exterior()
    jacobian = divergence(dx, dbarpsi, dpsi)
    delta_action = vary(action, dx, dbarpsi, dpsi)
    delta_observable = vary(observable, dx, dbarpsi, dpsi)
    equal(jacobian, 0)
    equal(delta_action, epsilon * x * psi * xi)
    equal(delta_observable, (Exterior.scalar(m * x ** 2) + barpsi * psi) * xi)
    ward = normalized_gaussian(delta_observable, stiffness)
    insertion = normalized_gaussian(observable * delta_action, stiffness)
    equal(ward, insertion)
    equal(ward, -epsilon / (m * (m ** 2 + epsilon)) * xi)
    equal(ward.substitute(epsilon, 0), 0)
    equal(ward.substitute(epsilon, m ** 3), -xi * (1 / (1 + m)))
    assert limit(ward.coefficient(4).subs(epsilon, m ** 3), m, 0, dir="+") == -1
    z_squared = 2 * pi / (1 + m)
    assert simplify(z_squared - pi - pi * (1 - m) / (1 + m)) == 0
    assert simplify(2 * pi - z_squared - 2 * pi * m / (1 + m)) == 0
    print("Gaussian: delta S=epsilon*x*psi*xi; <delta(barpsi*x)>=-epsilon/[m*(m^2+epsilon)]*xi.")
    print("epsilon=m^3: Ward=-xi/(1+m), Z^2=2*pi/(1+m); pi<=Z^2<=2*pi for 0<m<=1.")


def haar_jacobian_control():
    # A circle is compact and has no boundary. Normalize its Haar integral by 2*pi.
    action = m * barpsi * psi
    weight = one - action
    dx, dbarpsi, dpsi = sin(x) * psi * xi, Exterior(), Exterior()
    observable = cos(x) * barpsi
    equal(vary(action, dx, dbarpsi, dpsi), 0)
    jacobian = divergence(dx, dbarpsi, dpsi)
    equal(jacobian, cos(x) * psi * xi)

    def expectation(polynomial):
        integrated = berezin(polynomial * weight)
        return Exterior({
            mask: integrate(value, (x, 0, 2 * pi)) / (2 * pi * m)
            for mask, value in integrated.terms.items()
        })

    ward = expectation(vary(observable, dx, dbarpsi, dpsi))
    equal(ward, xi * (1 / (2 * m)))
    equal(ward, -expectation(observable * jacobian))
    print("Compact Haar control: delta S=0 but <delta(barpsi*cos x)>=xi/(2*m), supplied by Jacobian.")


def admissibility_boundary_control():
    # An interval models a genuine integration-domain boundary, not a gauge orbit.
    action = m * barpsi * psi
    weight = one - action
    dx, dbarpsi, dpsi = psi * xi, Exterior(), Exterior()
    observable = x * barpsi
    equal(vary(action, dx, dbarpsi, dpsi), 0)
    equal(divergence(dx, dbarpsi, dpsi), 0)
    bulk = berezin(vary(observable, dx, dbarpsi, dpsi) * weight)
    integrated_bulk = Exterior({mask: integrate(value, (x, 0, 1)) / m for mask, value in bulk.terms.items()})
    flux = berezin(observable * dx * weight)
    normalized_flux = (flux.substitute(x, 1) - flux.substitute(x, 0)) * (1 / m)
    equal(integrated_bulk, -xi * (1 / m))
    equal(integrated_bulk, normalized_flux)
    print("Boundary control: delta S=Jacobian=0; the exact normalized boundary Ward coefficient is -xi/m.")


def forward_leibniz_control():
    a, f, f_next, g, g_next = symbols("a f f_next g g_next", nonzero=True)
    difference = (f_next * g_next - f * g) / a - (f_next - f) * g / a - f * (g_next - g) / a
    assert simplify(difference - (f_next - f) * (g_next - g) / a) == 0
    assert simplify(difference.subs({f: 1, f_next: -1, g: 1, g_next: -1}) - 4 / a) == 0
    print("UV control: forward Leibniz defect=a*(difference f)*(difference g), exactly 4/a on alternating unit fields.")


if __name__ == "__main__":
    berezinian_sign_control()
    vanishing_denominator_control()
    supersymmetric_gaussian_amplification()
    haar_jacobian_control()
    admissibility_boundary_control()
    forward_leibniz_control()
    print("All exact quantum Ward controls passed; no continuum-limit assertion is tested.")
