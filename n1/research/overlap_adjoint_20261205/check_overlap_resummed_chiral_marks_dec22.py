"""Exact checks for the all-degree chiral mark resummation."""

from fractions import Fraction as F
from itertools import product

from sympy import Matrix, Rational, Symbol, cancel, diff, eye, expand


checks = 0


def verify(condition):
    global checks
    if not condition:
        raise AssertionError
    checks += 1


def invertible_resummation():
    t = Symbol("t", positive=True)
    for entries in product((F(-2, 3), F(0), F(3, 7)), repeat=4):
        mixing = Matrix(2, 2, entries)
        zero = Matrix.zeros(2)
        h = zero.row_join(mixing).col_join((-mixing.T).row_join(zero))
        full = eye(4) + t * (eye(4) + h)
        direct = expand(full.det())
        rho = t / (1 + t)
        b = mixing.T * mixing
        resummed = expand((1 + t) ** 4 * (eye(2) + rho**2 * b).det())
        verify(cancel(direct - resummed) == 0)

        # Twofold Majorana duplication makes the full determinant the square
        # of this Pfaffian ratio; its mark mean is the logarithmic derivative.
        mark_from_polynomial = expand(t * diff(direct, t))
        # Use the inverse directly after rational specialization below; the
        # symbolic identity is checked by clearing the determinant.
        for value in (Rational(1, 11), Rational(1, 3), Rational(2)):
            direct_value = direct.subs(t, value)
            conditional_mean = mark_from_polynomial.subs(t, value) / direct_value
            rho_value = value / (1 + value)
            theta = 2 * (
                rho_value**2
                * b
                * (eye(2) + rho_value**2 * b).inv()
            ).trace()
            predicted = 4 * value / (1 + value) + theta / (1 + value)
            verify(conditional_mean == predicted)
            verify(0 <= theta <= 4)
            verify(0 <= predicted <= 4)


def null_saturation():
    t = Symbol("t", positive=True)
    for zeros in ((0, 1), (0, 2), (1, 3), (2, 3)):
        entries = [0 if index in zeros else 1 for index in range(4)]
        polynomial = expand((Matrix.diag(*entries) + t * eye(4)).det())
        for value in (Rational(1, 13), Rational(1), Rational(5)):
            mean = (t * diff(polynomial, t) / polynomial).subs(t, value)
            verify(2 <= mean <= 4)


def complete_top_mixture():
    t = Symbol("t", positive=True)
    weights = [Rational(2, 7), Rational(3, 11), Rational(5, 13)]
    invertible = []
    for value in (Rational(1, 3), Rational(2, 5)):
        mixing = Matrix([[value, 0], [Rational(1, 7), -value]])
        zero = Matrix.zeros(2)
        h = zero.row_join(mixing).col_join((-mixing.T).row_join(zero))
        invertible.append(expand((eye(4) + t * (eye(4) + h)).det()))
    null = expand((Matrix.diag(0, 0, 1, 1) + t * eye(4)).det())
    fields = invertible + [null]
    partition = sum(weight * field for weight, field in zip(weights, fields, strict=True))

    for value in (Rational(1, 17), Rational(1, 2), Rational(3)):
        exact = (t * diff(partition, t) / partition).subs(t, value)
        numerator = 0
        for index, (weight, field) in enumerate(zip(weights, fields, strict=True)):
            field_value = field.subs(t, value)
            if index < 2:
                mixing_value = (Rational(1, 3), Rational(2, 5))[index]
                mixing = Matrix([[mixing_value, 0], [Rational(1, 7), -mixing_value]])
                b = mixing.T * mixing
                rho = value / (1 + value)
                theta = 2 * (rho**2 * b * (eye(2) + rho**2 * b).inv()).trace()
                mean = 4 * value / (1 + value) + theta / (1 + value)
            else:
                mean = (t * diff(field, t) / field).subs(t, value)
            numerator += weight * field_value * mean
        verify(exact == numerator / partition.subs(t, value))


def prediction_variance():
    # Uniform probability on sixteen states. F is parity and G is residue
    # modulo four; every term in the nested decomposition is nonzero.
    values = [F((7 * state + 3) % 19, 19) for state in range(16)]
    predictor = {0: F(1, 5), 1: F(2, 7)}

    def average(items):
        return sum(items, F(0)) / len(items)

    g_mean = {
        residue: average([values[state] for state in range(16) if state % 4 == residue])
        for residue in range(4)
    }
    f_mean = {
        parity: average([values[state] for state in range(16) if state % 2 == parity])
        for parity in range(2)
    }
    total = average(
        [(values[state] - predictor[state % 2]) ** 2 for state in range(16)]
    )
    fine = average([(values[state] - g_mean[state % 4]) ** 2 for state in range(16)])
    discarded = average(
        [(g_mean[state % 4] - f_mean[state % 2]) ** 2 for state in range(16)]
    )
    coarse = average(
        [(f_mean[state % 2] - predictor[state % 2]) ** 2 for state in range(16)]
    )
    verify(fine > 0 and discarded > 0 and coarse > 0)
    verify(total == fine + discarded + coarse)
    mean_value = average(values)
    mean_predictor = average([predictor[state % 2] for state in range(16)])
    verify(mean_value <= mean_predictor + total ** F(1, 2))


invertible_resummation()
null_saturation()
complete_top_mixture()
prediction_variance()
print(f"PASS {checks} checks")
