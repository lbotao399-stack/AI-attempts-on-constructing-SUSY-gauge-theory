"""Check the Clifford weights, radial moments, stiffness powers and spectral width."""

from fractions import Fraction
from math import factorial

from sympy import I, Matrix, Rational, diff, eye, kronecker_product, simplify, symbols, zeros
from sympy.physics.matrices import msigma


def check_frames():
    gamma0 = kronecker_product(msigma(3), eye(2))
    spatial = [kronecker_product(msigma(2), msigma(i)) for i in (1, 2, 3)]
    forward = (eye(4)+gamma0)/2
    frames = [
        ((0, 0, 1), (0, 1, 0)),
        ((Rational(3, 5), Rational(4, 5), 0), (Rational(4, 5), -Rational(3, 5), 0)),
        ((Rational(1, 3), Rational(2, 3), Rational(2, 3)),
         (Rational(2, 3), Rational(1, 3), -Rational(2, 3))),
    ]
    for direction, polarization in frames:
        assert Matrix(direction).dot(Matrix(polarization)) == 0
        assert Matrix(direction).dot(Matrix(direction)) == Matrix(polarization).dot(Matrix(polarization)) == 1
        n = sum((value*gamma for value, gamma in zip(direction, spatial)), zeros(4))
        v = sum((value*gamma for value, gamma in zip(polarization, spatial)), zeros(4))
        # After factoring out r/(2h), the linear pole-projector coefficient is this matrix.
        tilted = -I*gamma0*n
        electric, magnetic = -gamma0*v, I*n*v
        for spin in (-1, 1):
            projector = (eye(4)+spin*gamma0)/2
            first, second = (electric, magnetic) if spin < 0 else (magnetic, electric)
            leading = projector*first*forward
            assert simplify(projector*second*forward) == zeros(4)
            assert simplify(projector*second*tilted-leading) == zeros(4)
            assert simplify((leading.H*leading).trace()) == 2


def check_radial_and_products():
    h, c, inv_gap = symbols("h c inv_gap", positive=True)
    mean_radius = Rational(factorial(4), factorial(3))
    second_radius = Rational(factorial(5), factorial(3))
    mixed = mean_radius/(2*h)
    smaller = second_radius/(4*h**2)
    assert simplify(smaller-mixed**2) == 1/h**2

    rate = h+c*mean_radius*inv_gap
    relative_minus = 1-2*mixed*inv_gap
    relative_plus = -relative_minus
    num = rate**2*(relative_minus-relative_plus)/2
    den = rate*((1+relative_minus)+(1+relative_plus))/2
    assert simplify(diff(num, inv_gap).subs(inv_gap, 0)-(8*c*h-4*h)) == 0
    assert simplify(diff(den, inv_gap).subs(inv_gap, 0)) == 4*c
    assert simplify(diff(num/den, inv_gap).subs(inv_gap, 0)) == 4*c-4

    gram = Matrix([[1, mixed], [mixed, smaller]])
    energy = Matrix([[mean_radius, second_radius/(2*h)],
                     [second_radius/(2*h), factorial(6)/(4*factorial(3)*h**2)]])
    x = symbols("x")
    assert simplify(h**2 * (energy - x*gram).det() - (x**2-10*x+20)) == 0


def check_quantitative_window():
    box, tilt, gap = Fraction(1,64), Fraction(1,128), Fraction(1,2048)
    half = Fraction(1,2)
    # Negative powers of beta are represented by positive decay exponents.
    open_box = min(half-12*box, 1-8*box, half-21*box, 1-14*box, box)
    assert open_box == box
    assert min(open_box-tilt, Fraction(1,15)-tilt, box/2, tilt) == tilt
    assert half-gap-8*box > tilt
    # H^3 times the covariance and H^6 times the curvature maximum.
    dominant = min(tilt-3*gap, box-4*gap, half-6*gap)
    assert dominant == 13*gap > 12*gap > 7*gap
    # Convex interpolation to t=N/3 uses at least 1/3 of each short-time power.
    assert [w*gap/3 for w in (4,6,8)] == [Fraction(1,n) for n in (1536,1024,768)]
    assert Fraction(48,6)-Fraction(16,3) == Fraction(8,3) > 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    check_frames()
    check_radial_and_products()
    check_quantitative_window()
    print("Spin frames, radial and Ward coefficients, stiffness powers and spectral width passed.")
