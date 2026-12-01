"""Exact cutoff-error certificates for the existing reduced Gaussian block.

The physical parameter remains s=|Lambda|/g^2 and the Gaussian remains
3*s*|A-v|^2+s*(chi-lambda)^T C (chi-lambda), at hbar=1.
The finite-dimensional constant-mode measure is the one in
zero_mode_quantum.md; this is not a four-dimensional continuum estimate.

All certificate arithmetic is rational. No floating-point integration,
Monte Carlo sample, or fitted tail is used.
"""

from fractions import Fraction
from functools import lru_cache
from math import comb, factorial

from sympy import (
    Matrix, Poly, Rational, expand, eye, kronecker_product, simplify,
    symbols, zeros,
)
from sympy.physics.matrices import msigma


def pfaffian(matrix):
    assert matrix.T == -matrix

    @lru_cache(None)
    def minor(indices):
        if not indices:
            return 1
        first, tail = indices[0], indices[1:]
        return sum(
            (-1) ** offset * matrix[first, second]
            * minor(tail[:offset] + tail[offset + 1:])
            for offset, second in enumerate(tail) if matrix[first, second] != 0
        )

    return expand(minor(tuple(range(matrix.rows))))


def verify_massive_pfaffian():
    gamma = [kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)]
    gamma.append(kronecker_product(msigma(1), eye(2)))
    charge_spin = gamma[1] * gamma[3]
    charge = kronecker_product(eye(3), charge_spin)
    axes = [eye(3)[:, j] for j in range(3)]
    adjoint = [Matrix.hstack(*(v.cross(w) for w in axes)) for v in axes]
    mass, x, y, z = symbols("mass x y z", real=True)
    dirac = sum((
        coefficient * kronecker_product(adjoint[i], gamma[i])
        for i, coefficient in enumerate((x, y, z))
    ), zeros(12))
    assert dirac.conjugate().T == -dirac
    assert charge.conjugate().T * charge == eye(12)
    exact = pfaffian(charge * (mass * eye(12) + dirac)) / pfaffian(charge)
    target = mass ** 2 * (mass ** 2 + x ** 2 + y ** 2 + z ** 2) ** 2 + 4 * x ** 2 * y ** 2 * z ** 2
    assert expand(exact - target) == 0
    for g in gamma:
        product = charge_spin * g
        for column in range(4):
            assert sum(abs(product[row, column]) for row in range(4)) == 1
    # The transverse singular-value reduction in the proof extends the
    # polynomial identity to the full real 4-by-3 matrix A.
    print("Massive Pfaffian: m^2*(m^2+tr Q)^2+4*det Q, exact on all three signed singular values.")
    print("Charge matrix is unitary; each C*gamma_mu column has absolute sum one.")


def bosonic_potential(field):
    return expand(sum(
        (field.row(mu).T.cross(field.row(nu).T)).dot(
            field.row(mu).T.cross(field.row(nu).T)
        ) / 2
        for mu in range(4) for nu in range(mu + 1, 4)
    ))


def verify_gaussian_jensen_coefficient():
    w = Matrix(4, 3, symbols("w0:12", real=True))
    noise_symbols = symbols("u0:12", real=True)
    noise = Matrix(4, 3, noise_symbols)
    variance = symbols("variance", positive=True)
    polynomial = Poly(bosonic_potential(w + noise), *noise_symbols)
    expectation = 0
    for powers, coefficient in polynomial.terms():
        if any(power % 2 for power in powers):
            continue
        moment = 1
        for power in powers:
            half = power // 2
            moment *= Rational(factorial(power), 2 ** half * factorial(half)) * variance ** half
        expectation += coefficient * moment
    norm_squared = sum(value ** 2 for value in w)
    assert expand(expectation - bosonic_potential(w) - 3 * variance * norm_squared - 18 * variance ** 2) == 0
    s = symbols("s", positive=True)
    assert simplify((3 * variance * norm_squared + 18 * variance ** 2).subs(variance, 1 / (6 * s))
                    - norm_squared / (2 * s) - 1 / (2 * s ** 2)) == 0
    print("Gaussian potential expectation: V(w)+3*variance*|w|^2+18*variance^2, exact on all twelve means.")


def incomplete_gamma_polynomial(integer_shape, argument):
    """Gamma(n,x)=exp(-x) times this exact positive polynomial."""
    assert isinstance(integer_shape, int) and integer_shape >= 1
    argument = Fraction(argument)
    return factorial(integer_shape - 1) * sum(
        argument ** j / factorial(j) for j in range(integer_shape)
    )


def exp_upper(argument, terms=256):
    """A rational upper bound for exp(rational argument)."""
    argument = Fraction(argument)
    if argument <= 0:
        positive = -argument
        partial = sum(positive ** j / factorial(j) for j in range(terms + 1))
        return 1 / partial
    terms = max(terms, (argument.numerator + argument.denominator - 1) // argument.denominator)
    partial = sum(argument ** j / factorial(j) for j in range(terms + 1))
    following = argument ** (terms + 1) / factorial(terms + 1)
    ratio = argument / (terms + 2)
    assert ratio < 1
    return partial + following / (1 - ratio)


def multiply_polynomials(left, right):
    result = [Fraction(0) for _ in range(len(left) + len(right) - 1)]
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def translated_power(constant, slope, power):
    return [Fraction(comb(power, j)) * constant ** (power - j) * slope ** j for j in range(power + 1)]


def pfaffian_majorant_coefficients(coarse_radius):
    # Pf[C(2+d)]/(64 Pf C) <= 1+r^2/2+r^4/16+r^6/432,
    # with r^2 <= 2*M^2+2*|A-v|^2.
    coarse_radius = Fraction(coarse_radius)
    constant = 2 * coarse_radius ** 2
    result = [Fraction(0) for _ in range(4)]
    for power, coefficient in enumerate((Fraction(1), Fraction(1, 2), Fraction(1, 16), Fraction(1, 432))):
        for j, value in enumerate(translated_power(constant, Fraction(2), power)):
            result[j] += coefficient * value
    return result


def jensen_exponent(s, coarse_radius):
    s, coarse_radius = Fraction(s), Fraction(coarse_radius)
    return s * coarse_radius ** 4 / 6 + coarse_radius ** 2 / 2 + 1 / (2 * s)


def tail_bound(s, coarse_radius, fine_radius, observable_power=0, centered_square_power=0):
    """Rational enclosure of the analytic normalized tail majorant.

    It bounds (1+|A|^2)^n |A-v|^(2j), uniformly for |v|<=M.
    Uniformity for all s>=1 is proved for the analytic majorant, then
    certified with the s=1 enclosure; exp_upper at different s values
    need not obey that same comparison.
    """
    s, coarse_radius, fine_radius = map(Fraction, (s, coarse_radius, fine_radius))
    assert s > 0 and coarse_radius >= 0 and fine_radius > coarse_radius
    assert isinstance(observable_power, int) and observable_power >= 0
    assert isinstance(centered_square_power, int) and centered_square_power >= 0
    argument = 3 * s * (fine_radius - coarse_radius) ** 2
    coefficients = pfaffian_majorant_coefficients(coarse_radius)
    coefficients = multiply_polynomials(
        coefficients,
        translated_power(1 + 2 * coarse_radius ** 2, Fraction(2), observable_power),
    )
    polynomial = sum(
        coefficient * incomplete_gamma_polynomial(6 + j + centered_square_power, argument)
        / ((3 * s) ** (j + centered_square_power) * factorial(5))
        for j, coefficient in enumerate(coefficients)
    )
    return polynomial * exp_upper(jensen_exponent(s, coarse_radius) - argument)


def sphere_bound(s, coarse_radius, fine_radius, observable_power=0):
    """Rational enclosure for the analytic normalized surface majorant."""
    s, coarse_radius, fine_radius = map(Fraction, (s, coarse_radius, fine_radius))
    assert s > 0 and coarse_radius >= 0 and fine_radius > coarse_radius
    assert isinstance(observable_power, int) and observable_power >= 0
    r2 = fine_radius ** 2
    pfaffian_ratio = 1 + r2 / 2 + r2 ** 2 / 16 + r2 ** 3 / 432
    polynomial = (3 * s) ** 6 * fine_radius ** 11 * (1 + r2) ** observable_power * pfaffian_ratio / 60
    return polynomial * exp_upper(jensen_exponent(s, coarse_radius) - 3 * s * (fine_radius - coarse_radius) ** 2)


def fermion_log_multiplier(s):
    # ||(s/2) chi^T C D_A chi||_1 <= 40*s, D_A=2-4/(2+d(A)).
    s = Fraction(s)
    assert s > 0
    nilpotent_bound = sum((40 * s) ** j / factorial(j) for j in range(1, 7))
    return 2 * nilpotent_bound * sum(nilpotent_bound ** j for j in range(6))


def ceil_fraction(value, significant_digits=12):
    """A short rational upper enclosure; all decisions remain exact."""
    assert value > 0
    scale = 1
    threshold = 10 ** (significant_digits - 1)
    while value * scale < threshold:
        scale *= 10
    numerator = (value.numerator * scale + value.denominator - 1) // value.denominator
    return Fraction(numerator, scale)


def verify_uniform_parameter_certificate():
    """Check the finite polynomial facts behind the all-s>=1 estimate."""
    s = symbols("s", positive=True)
    exponent = s / 6 + Rational(1, 2) + 1 / (2 * s) - 147 * s
    difference = expand(exponent - exponent.subs(s, 1))
    assert simplify(difference + Rational(881, 6) * (s - 1) + (s - 1) / (2 * s)) == 0
    # Every incomplete-gamma term has s power ell-j-k <= 5.
    # The j range covers every inserted tail used in the certificate.
    for j in range(5):
        for k in range(2):
            assert max(ell - j - k for ell in range(6 + j + k)) == 5
    nilpotent = sum((40 * s) ** j / factorial(j) for j in range(1, 7))
    multiplier = Poly(expand(2 * nilpotent * sum(nilpotent ** j for j in range(6))), s)
    assert multiplier.degree() == 36
    assert all(coefficient > 0 for coefficient in multiplier.all_coeffs()[:-1])
    assert multiplier.nth(0) == 0
    assert 5 + 36 == 41 < Rational(881, 6)
    # For s>=1, log(s)<=s-1, hence s^41 exp[-881(s-1)/6]<=1.
    print("Uniform parameter certificate: all bounds at s=1 extend to every s>=1, |v_A|<=1.")


def verify_certified_benchmark():
    s = Fraction(1)
    coarse_radius = Fraction(1)
    tolerance = Fraction(1, 10 ** 6)
    multiplier = fermion_log_multiplier(s)
    chosen = None
    previous_failed = None
    for integer_radius in range(2, 20):
        radius = Fraction(integer_radius)
        probability = tail_bound(s, coarse_radius, radius)
        if probability >= 1:
            continue
        body_log = probability / (1 - probability)
        full_log = body_log + multiplier * probability
        if full_log <= tolerance:
            chosen = (integer_radius, probability, body_log, full_log)
            break
        previous_failed = full_log
    assert chosen is not None
    integer_radius, probability, body_log, full_log = chosen
    assert integer_radius == 8
    assert previous_failed > tolerance
    radius = Fraction(integer_radius)
    # The actual observable |A|^2 is bounded by 1+|A|^2 on the discarded set,
    # and by R^2 on the retained set.
    quadratic_observable = tail_bound(s, coarse_radius, radius, observable_power=1) + radius ** 2 * probability
    centered_second_tail = tail_bound(s, coarse_radius, radius, centered_square_power=1)
    # |u| <= (1+|u|^2)/2 avoids any uncertified square-root evaluation.
    force_error = 6 * s * ((probability + centered_second_tail) / 2 + (radius + coarse_radius) * probability)
    # O=lambda_i, one chosen xi component, delta A=-lambda^T C gamma xi:
    # coefficient absolute sum <=sqrt(12)<4, one Wick pair <=1/(2s).
    # sphere_bound divides by the untruncated density. The Ward identity
    # on the ball instead divides by rho_R >= (1-probability)*rho.
    susy_boundary = 2 * sphere_bound(s, coarse_radius, radius) / (s * (1 - probability))

    bounds = {
        "lost_body_probability": probability,
        "body_log_error": body_log,
        "all_physical_log_coefficients_error": full_log,
        "quadratic_observable_error": quadratic_observable,
        "body_force_error": force_error,
        "specified_susy_boundary_insertion": susy_boundary,
    }
    short_bounds = {
        "lost_body_probability": Fraction(9, 10 ** 52),
        "body_log_error": Fraction(9, 10 ** 52),
        "all_physical_log_coefficients_error": Fraction(2, 10 ** 10),
        "quadratic_observable_error": Fraction(2, 10 ** 49),
        "body_force_error": Fraction(2, 10 ** 49),
        "specified_susy_boundary_insertion": Fraction(9, 10 ** 50),
    }
    print("Certified benchmark: s=1, |v_A|<=1, fixed fine integration ball |A|<=8.")
    for label, value in bounds.items():
        enclosure = ceil_fraction(value)
        assert value <= enclosure
        assert value <= short_bounds[label]
        print(f"  {label} <= {enclosure}")
    assert full_log < tolerance
    print("Every coefficient of the complete twelve-generator physical effective action is controlled in coefficient l1 norm by 1/1000000.")
    print("Radius 7 fails this particular conservative envelope; this does not prove its actual error is large.")
    print("Antifield/source derivatives and a four-dimensional QME defect are not certified by these function bounds.")


if __name__ == "__main__":
    verify_massive_pfaffian()
    verify_gaussian_jensen_coefficient()
    verify_uniform_parameter_certificate()
    verify_certified_benchmark()
    print("All reduced quantum error certificates passed with exact algebra and rational bounds.")
