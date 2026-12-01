"""Exact residual-to-Ward certificate for the constant SU(2) joint block.

The action and Gaussian precisions are exactly those of joint_bv.md on
constant physical fields. One Picard step is used instead of an exact
stationary lift. The program checks the resulting NONZERO supersymmetry
defect against its exact residual formula and a rational upper bound.

This is a genuine four-dimensional SU(2) constant-sector calculation, not
a continuum-limit or nonconstant-background certificate. The norm is a
coefficient norm of a finite Grassmann algebra; no numerical absolute
value is assigned to an odd variable. The existing |Lambda|/g^2 action
factor is retained in the mathematical statement and stripped in code.
"""

from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from sympy import Rational, im, re


spec = spec_from_file_location("quartic_pullback_algebra", Path(__file__).with_name("quartic_pullback.py"))
algebra = module_from_spec(spec)
spec.loader.exec_module(algebra)


def checked_rational(value):
    if not isinstance(value, (int, Fraction)):
        raise TypeError("Use integers or Fraction values, not floating-point inputs.")
    return Fraction(value)


def picard_bound(gauge_norm, gluino_norm):
    a, f = checked_rational(gauge_norm), checked_rational(gluino_norm)
    if min(a, f) < 0:
        raise ValueError("Field norm bounds must be nonnegative.")
    da = (a**3 + 2*f*f)/6
    df = a*f/2
    eb = 3*a*a*da + 3*a*da*da + da**3 + 4*f*df + 2*df*df
    ef = da*f + a*df + da*df
    wa = 2*a*a*(f+df) + f*(a+da)**2/3
    wf = 2*f*(f+df) + a*(a+da)**2/4
    return {
        "gauge_step": da,
        "gluino_step": df,
        "gauge_residual": eb,
        "gluino_residual": ef,
        "gauge_tangent_mismatch_per_parameter": wa,
        "gluino_tangent_mismatch_per_parameter": wf,
        "Ward_defect_per_parameter": eb*wa + ef*wf,
    }


def rational_complex_norm(value):
    value = abs(re(value)) + abs(im(value))
    numerator, denominator = value.as_numer_denom()
    return Fraction(int(numerator), int(denominator))


def norm(polynomial):
    return sum((rational_complex_norm(x) for x in polynomial.values()), Fraction(0))


def vector_norm(vector):
    return sum((norm(x) for x in vector), Fraction(0))


def force(waves, fields):
    a, _ = fields
    result = [{} for _ in range(12)]
    for mu in range(4):
        for nu in range(4):
            if mu == nu:
                continue
            inner = waves.bracket(a[3*mu:3*mu+3], a[3*nu:3*nu+3])
            value = waves.bracket(a[3*nu:3*nu+3], inner)
            for c in range(3):
                result[3*mu+c] = waves.add((1, result[3*mu+c]), (1, value[c]))
    return result


def current(waves, fields):
    # quadratic_map's gauge component is j/6, with the original C and colors.
    return [waves.add((6, x)) for x in waves.quadratic_map(fields)[0]]


def lift(waves, fields):
    a, chi = fields
    eg, j = force(waves, fields), current(waves, fields)
    dchi = waves.dirac(fields, nonlinear=True, derivative=False)
    return (
        [waves.add((1, x), (-Rational(1, 6), y), (-Rational(1, 6), z))
         for x, y, z in zip(a, eg, j)],
        [waves.add((1, x), (-Rational(1, 2), y)) for x, y in zip(chi, dchi)],
    )


def spin_pairing(waves, left, right):
    return waves.add(*[
        (algebra.charge[alpha, beta], waves.mul(left[4*c+alpha], right[4*c+beta]))
        for c in range(3) for alpha in range(4) for beta in range(4)
        if algebra.charge[alpha, beta]
    ])


def blocked_action(waves, fields):
    lifted = lift(waves, fields)
    displacement = waves.fields_add((1, fields), (-1, lifted))
    return waves.add(
        (1, waves.action(lifted)),
        *[(3, waves.mul(x, x)) for x in displacement[0]],
        (1, spin_pairing(waves, displacement[1], displacement[1])),
    )


def residual(waves, fields, lifted):
    displacement = waves.fields_add((1, lifted), (-1, fields))
    eg, j = force(waves, lifted), current(waves, lifted)
    dchi = waves.dirac(lifted, nonlinear=True, derivative=False)
    return (
        [waves.add((1, x), (1, y), (6, z)) for x, y, z in zip(eg, j, displacement[0])],
        [waves.add((1, x), (2, y)) for x, y in zip(dchi, displacement[1])],
    )


def dense_fields(waves, budget):
    budget = Rational(budget.numerator, budget.denominator)
    weights = (1, -2, 1, 2, 1, -1, -1, 3, 2, 2, -1, 1)
    total = sum(abs(x) for x in weights)
    a = [{0: budget*x/total} for x in weights]
    # This exact dense evaluation probes one- and three-gluino terms. Higher
    # Grassmann degrees of the full Picard polynomial are covered by the
    # general norm proof, not exhaustively by this three-generator sample.
    raw = [[(i+2)*(j+3) % 7-3 for j in range(3)] for i in range(12)]
    total = sum(abs(x) for row in raw for x in row)
    chi = [{1 << j: budget*x/total for j, x in enumerate(row) if x} for row in raw]
    return a, chi


def check_nonzero_ward_control():
    waves = algebra.Waves([(0, 0, 0, 0)]*4, (0, 1, 2))
    budget = Fraction(1, 20)
    fields = dense_fields(waves, budget)
    assert vector_norm(fields[0]) == vector_norm(fields[1]) == budget
    bound = picard_bound(budget, budget)
    assert bound["Ward_defect_per_parameter"] < Fraction(1, 10**6)
    lifted = lift(waves, fields)
    e = residual(waves, fields, lifted)
    assert vector_norm(e[0]) <= bound["gauge_residual"]
    assert vector_norm(e[1]) <= bound["gluino_residual"]
    values = []
    for parameter in range(4):
        variation = waves.fields_add((1, waves.susy(lifted, parameter, 1)),
                                     (1, waves.susy(lifted, parameter, 2)))
        shifted = waves.fields_add((1, fields), (1, variation))
        tangent = waves.fields_add((1, lift(waves, shifted)), (-1, lifted))
        mismatch = waves.fields_add((1, tangent), (-1, variation))
        assert vector_norm(mismatch[0]) <= bound["gauge_tangent_mismatch_per_parameter"]
        assert vector_norm(mismatch[1]) <= bound["gluino_tangent_mismatch_per_parameter"]
        direct = waves.add((1, blocked_action(waves, shifted)), (-1, blocked_action(waves, fields)))
        paired = waves.add(
            *[(1, waves.mul(x, y)) for x, y in zip(e[0], mismatch[0])],
            (1, spin_pairing(waves, mismatch[1], e[1])),
        )
        assert not waves.add((1, direct), (-1, paired))
        assert direct  # A small nonzero error is deliberately retained.
        assert norm(direct) <= bound["Ward_defect_per_parameter"]
        # Negative control: residual small is not residual zero.
        assert norm(direct) > 0
        values.append(norm(direct))
    print("Actual constant SU(2) joint block: all four nonzero Ward defects equal the full residual pairing.")
    print("Dense noncommuting gauge/gluino coefficient norms: a=f=1/20, parameter norm=1.")
    print("Uniform rational Ward bound:", bound["Ward_defect_per_parameter"], "< 1/1000000.")
    print("All four exact direct coefficients lie inside that bound; setting the defect to zero fails.")


def check_stationary_response():
    # The exact noncommuting constant branch in joint_bv.md has
    # r^3+6r=6h. Its derivative is >=6 on the real line.
    h = Fraction(1, 2)
    r = h
    errors = []
    for step in range(3):
        e = r**3 + 6*r-6*h
        errors.append(abs(e)/6)
        if step == 0:
            assert r == Fraction(1, 2) and e == Fraction(1, 8)
        if step == 1:
            assert r == Fraction(13, 27) and e == Fraction(10, 19683)
        if step == 2:
            assert r == Fraction(63443, 131787)
        r -= e/(3*r*r+6)
    assert errors[2] < errors[1] < errors[0]
    print("Noncommuting constant stationary branch: exact Newton residual bounds", tuple(errors))


if __name__ == "__main__":
    check_nonzero_ward_control()
    check_stationary_response()
