"""Exact nonconstant SU(2) residual/response certificate.

The Fourier band lift is the one in nonconstant_band_control.md. Full
products are formed before projection, with unbounded integer mode labels.
The example is transverse, nonconstant and non-Abelian. Its Ward defect is
nonzero and is exactly the omitted response paired with the omitted Euler
derivative. Discarding the latter gives a deliberately incorrect zero.

The common existing |Lambda| <T0,T0>/g^2 factor is displayed in the proof
and stripped in this algebra replay. There is no numerical Fourier cutoff
inside a nonlinear product and no floating-point arithmetic.
"""

from itertools import combinations

from sympy import I, Rational, expand, eye, kronecker_product, symbols
from sympy.physics.matrices import msigma


gamma = tuple(kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)) + (
    kronecker_product(msigma(1), eye(2)),
)
charge = gamma[1] * gamma[3]
zero_mode = (0, 0, 0, 0)
u, v, w, frequency = symbols("u v w frequency", real=True)


def add(*terms):
    result = {}
    for factor, polynomial in terms:
        for key, coefficient in polynomial.items():
            result[key] = result.get(key, 0) + factor * coefficient
    return {key: value for key, coefficient in result.items()
            if (value := expand(coefficient)) != 0}


def mul(left, right):
    result = {}
    for (p, a), x in left.items():
        for (q, b), y in right.items():
            if a & b:
                continue
            # Exterior generators are eta (bit 0), zeta (bit 1).
            sign = -1 if (a & 2) and (b & 1) else 1
            key = (tuple(pi + qi for pi, qi in zip(p, q)), a | b)
            result[key] = result.get(key, 0) + sign * x * y
    return {key: value for key, coefficient in result.items()
            if (value := expand(coefficient)) != 0}


def derivative(polynomial, direction):
    return add((1, {
        key: I * frequency * key[0][direction] * value
        for key, value in polynomial.items() if key[0][direction]
    }))


def retained(polynomial):
    return {key: value for key, value in polynomial.items()
            if sum(abs(n) for n in key[0]) <= 1}


def average(polynomial):
    return {mask: value for (mode, mask), value in polynomial.items()
            if mode == zero_mode}


def fields_add(*terms):
    return tuple([
        add(*[(factor, fields[part][component]) for factor, fields in terms])
        for component in range(12)
    ] for part in range(2))


def project_fields(fields):
    return tuple([retained(component) for component in part] for part in fields)


def bracket(left, right):
    return [add(
        (1, mul(left[(c + 1) % 3], right[(c + 2) % 3])),
        (-1, mul(left[(c + 2) % 3], right[(c + 1) % 3])),
    ) for c in range(3)]


def divergence(fields):
    a, _ = fields
    return [add(*[(1, derivative(a[3 * mu + c], mu)) for mu in range(4)])
            for c in range(3)]


def strength(fields):
    a, _ = fields
    output = {}
    for mu, nu in combinations(range(4), 2):
        nonlinear = bracket(a[3 * mu:3 * mu + 3], a[3 * nu:3 * nu + 3])
        output[mu, nu] = [add(
            (1, derivative(a[3 * nu + c], mu)),
            (-1, derivative(a[3 * mu + c], nu)),
            (1, nonlinear[c]),
        ) for c in range(3)]
    return output


def dirac(fields):
    a, psi = fields
    output = [{} for _ in range(12)]
    for mu in range(4):
        for beta in range(4):
            nonlinear = bracket(a[3 * mu:3 * mu + 3],
                                [psi[4 * c + beta] for c in range(3)])
            for c in range(3):
                value = add((1, derivative(psi[4 * c + beta], mu)),
                            (1, nonlinear[c]))
                for alpha in range(4):
                    output[4 * c + alpha] = add(
                        (1, output[4 * c + alpha]), (gamma[mu][alpha, beta], value))
    return output


def current(fields):
    _, psi = fields
    output = [{} for _ in range(12)]
    for mu in range(4):
        matrix = charge * gamma[mu]
        for a in range(3):
            for b, c, sign in (((a + 2) % 3, (a + 1) % 3, 1),
                               ((a + 1) % 3, (a + 2) % 3, -1)):
                for alpha in range(4):
                    for beta in range(4):
                        output[3 * mu + a] = add(
                            (1, output[3 * mu + a]),
                            (Rational(sign, 2) * matrix[alpha, beta],
                             mul(psi[4 * b + alpha], psi[4 * c + beta])))
    return output


def gauge_euler(fields):
    a, _ = fields
    curvature = strength(fields)
    div = divergence(fields)
    output = current(fields)
    for mu in range(4):
        for c in range(3):
            output[3 * mu + c] = add(
                (1, output[3 * mu + c]), (-1, derivative(div[c], mu)))
        for nu in range(4):
            if nu == mu:
                continue
            f_nu_mu = curvature[nu, mu] if nu < mu else [
                add((-1, value)) for value in curvature[mu, nu]
            ]
            nonlinear = bracket(a[3 * nu:3 * nu + 3], f_nu_mu)
            for c in range(3):
                output[3 * mu + c] = add(
                    (1, output[3 * mu + c]),
                    (-1, derivative(f_nu_mu[c], nu)), (-1, nonlinear[c]))
    return output


def spin_pairing(left, right):
    return add(*[
        (charge[alpha, beta], mul(left[4 * c + alpha], right[4 * c + beta]))
        for c in range(3) for alpha in range(4) for beta in range(4)
        if charge[alpha, beta]
    ])


def action(fields):
    _, psi = fields
    output = add((Rational(1, 2), spin_pairing(psi, dirac(fields))))
    for values in strength(fields).values():
        for value in values:
            output = add((1, output), (Rational(1, 2), mul(value, value)))
    for value in divergence(fields):
        output = add((1, output), (Rational(1, 2), mul(value, value)))
    return output


def susy(fields):
    _, psi = fields
    da, dp = ([{} for _ in range(12)], [{} for _ in range(12)])
    parameter = {(zero_mode, 2): I}  # xi = i e_4 zeta.
    for mu in range(4):
        matrix = charge * gamma[mu]
        for c in range(3):
            da[3 * mu + c] = add(*[
                (-matrix[alpha, 3], mul(psi[4 * c + alpha], parameter))
                for alpha in range(4)
            ])
    for (mu, nu), values in strength(fields).items():
        matrix = -gamma[mu] * gamma[nu]
        for c in range(3):
            for alpha in range(4):
                dp[4 * c + alpha] = add(
                    (1, dp[4 * c + alpha]),
                    (matrix[alpha, 3], mul(values[c], parameter)))
    return da, dp


def cosine(direction, amplitude, mask=0):
    output = {}
    for sign in (-1, 1):
        mode = tuple(sign if mu == direction else 0 for mu in range(4))
        output[mode, mask] = amplitude / 2
    return output


def example_fields():
    a, psi = ([{} for _ in range(12)], [{} for _ in range(12)])
    a[3 * 1 + 0] = cosine(0, u)
    a[3 * 2 + 1] = cosine(1, v)
    psi[4 * 1 + 0] = cosine(1, w, 1)
    return a, psi


def verify_block_response(variation):
    # The exact smooth weight multipliers need not be numerically evaluated.
    # On this alias-free support they cancel algebraically on retained modes.
    all_modes = sorted({key[0] for part in variation for component in part for key in component})
    multipliers = {mode: symbols(f"rho_{index}", nonzero=True)
                   for index, mode in enumerate(all_modes)}
    reconstructed = []
    for part in variation:
        row = []
        for polynomial in part:
            blocked = {key: multipliers[key[0]] * coefficient
                       for key, coefficient in polynomial.items()}
            row.append({key: expand(coefficient / multipliers[key[0]])
                        for key, coefficient in retained(blocked).items()})
        reconstructed.append(row)
    assert tuple(reconstructed) == project_fields(variation)
    assert all(max(abs(n) for n in mode) <= 2 for mode in all_modes)
    assert len({tuple(n % 32 for n in mode) for mode in all_modes}) == len(all_modes)


def verify_nonconstant_identity():
    fields = example_fields()
    assert not any(divergence(fields))
    assert (eye(4)[:, 0].T * charge * gamma[2] * (I * eye(4)[:, 3]))[0] == 1
    variation = susy(fields)
    verify_block_response(variation)
    projected = project_fields(variation)
    mismatch = fields_add((1, projected), (-1, variation))
    assert not any(mismatch[0])
    assert any(mismatch[1])

    full_shift = fields_add((1, fields), (1, variation))
    assert not average(add((1, action(full_shift)), (-1, action(fields))))
    projected_shift = fields_add((1, fields), (1, projected))
    direct = average(add((1, action(projected_shift)), (-1, action(fields))))

    e = gauge_euler(fields), dirac(fields)
    paired = average(add(
        *[(1, mul(x, y)) for x, y in zip(e[0], mismatch[0])],
        (1, spin_pairing(mismatch[1], e[1])),
    ))
    assert direct == paired == {3: -u**2 * v * w / 4}

    high_e = [add((1, x), (-1, retained(x))) for x in e[1]]
    assert any(high_e)
    assert average(spin_pairing(mismatch[1], high_e)) == direct
    # The omitted-Euler negative control: this produces a false zero.
    assert not average(spin_pairing(mismatch[1], [retained(x) for x in e[1]]))
    assert direct

    # Full products were retained: the gauge Euler derivative really reaches
    # mode norm three, whereas the original fields have mode norm one.
    assert max(sum(abs(n) for n in key[0]) for component in e[0] for key in component) == 3
    assert max(sum(abs(n) for n in key[0]) for component in e[1] for key in component) == 2
    actual = direct[3].subs({u: Rational(1, 100), v: Rational(1, 100), w: Rational(1, 100)})
    assert actual == -Rational(1, 400000000)
    print("Exact nonconstant SU(2) Ward defect: -u^2 v w eta zeta / 4.")
    print("All omitted modes retained; projecting the Euler derivative first gives the wrong zero.")
    print("At u=v=w=1/100 the nonzero coefficient is -1/400000000.")


def verify_uniform_constants():
    support = Rational(13, 8)
    maximum_band = Rational(4, 13)
    assert support * maximum_band == Rational(1, 2)
    lower_multiplier = 1 - (support * maximum_band)**2 / 2
    assert lower_multiplier == Rational(7, 8)
    coarse_radius = Rational(1, 32)
    fine_radius = coarse_radius / lower_multiplier
    assert fine_radius == Rational(1, 28)
    bound = fine_radius**4 / 2
    assert bound == Rational(1, 1229312)
    assert bound < Rational(1, 10**6)
    # pi<4 suffices for k=pi/16 to fit the retained band on period 32.
    assert Rational(4, 16) < maximum_band
    assert 3 * maximum_band < 3  # and 3 < pi, hence no possible alias.
    print("Uniform inverse-block bound 8/7; normalized Ward bound 1/1229312 < 1/1000000.")


if __name__ == "__main__":
    verify_nonconstant_identity()
    verify_uniform_constants()
    print("All exact nonconstant band certificates passed.")
