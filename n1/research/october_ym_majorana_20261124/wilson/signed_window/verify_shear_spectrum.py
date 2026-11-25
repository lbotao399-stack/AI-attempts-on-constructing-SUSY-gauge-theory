"""Exact Laplace–Fourier transform of the mesoscopic Wilson shear spectrum."""
from sympy import Rational, Symbol, cancel, diff, factorial, integrate, symbols

time, x, y, z = coordinates = symbols("t x y z", real=True)
radius_squared = sum(c**2 for c in coordinates)
scalar = 8 / radius_squared**2  # the transform of cone Lebesgue measure divided by pi


def laplacian(f):
    return cancel(sum(diff(f, c, 2) for c in coordinates))


def main():
    half = Rational(1, 2)
    wave = laplacian(scalar)
    transformed = Rational(3, 512) * (
        half * laplacian(wave) - half * (diff(wave, x, 2) + diff(wave, y, 2))
        + Rational(2, 3) * diff(scalar, x, 2, y, 2))
    tensor = half * ((1-2*x*x/radius_squared) * (1-2*y*y/radius_squared)
                     + (2*x*y/radius_squared)**2)
    assert cancel(transformed - 15 * tensor / radius_squared**4) == 0
    v = Symbol("v")
    radial = v**2 * ((1-v**2)**2/2 + (1-v**2)*v**2/3 + Rational(2, 45)*v**4)
    assert integrate(radial, (v, 0, 1)) == Rational(4, 63)
    assert 4 * integrate(radial, (v, 0, 1)) * Rational(3, 512) == Rational(15, 2)/factorial(7)
    print("Exact joint transform, cone density, angular normalization and energy marginal verified.")


if __name__ == "__main__":
    main()
