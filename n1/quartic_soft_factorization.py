"""Exact algebra certificates for quartic_soft_factorization.md.

The analytic theorem is proved in the accompanying note. This script checks
its explicit Clifford division and module maps, the regularity of the third
momentum on the common characteristic variety, and two strong negative
controls. It does not evaluate Craig's full reconstruction, construct the
missing common-origin quartic germ, or prove the original S4 passes that test.

All coefficients are exact. Run: python3 -I -B n1/quartic_soft_factorization.py
"""

from sympy import (
    I, Matrix, Poly, expand, eye, groebner, kronecker_product, symbols, zeros,
)
from sympy.physics.matrices import msigma


gamma = tuple(kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)) + (
    kronecker_product(msigma(1), eye(2)),
)
charge = gamma[1] * gamma[3]


def equal(left, right):
    if hasattr(left, "shape"):
        assert left.shape == right.shape
        assert (left - right).applyfunc(expand) == zeros(*left.shape)
    else:
        assert expand(left - right) == 0


def slash(momentum):
    return sum((x * g for x, g in zip(momentum, gamma)), zeros(4))


def wedge(left, right):
    return Matrix([
        left[mu] * right[nu] - left[nu] * right[mu]
        for mu in range(4) for nu in range(mu + 1, 4)
    ])


def clifford_and_convergent_division():
    """Check the exact polynomial formula underlying convergent division."""
    for mu in range(4):
        for nu in range(4):
            equal(gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu],
                  2 * int(mu == nu) * eye(4))

    k1, k2, k3, t, spectator = symbols("k1 k2 k3 t spectator")
    momentum = Matrix([k1, k2, k3, t])
    dirac = I * slash(momentum)
    coefficients = (
        Matrix([1 + spectator, k1, k2 + k3, 2]),
        Matrix([k2, 2, spectator, -k1]),
        Matrix([1, -1, k3, spectator + 2]),
        Matrix([spectator, k1 - k2, 3, -2]),
        Matrix([2, 1, -1, 3]),
    )
    polynomial = sum((t**n * vector for n, vector in enumerate(coefficients)), zeros(4, 1))

    for transposed in (False, True):
        kinetic = dirac.T if transposed else dirac
        last_gamma = gamma[3].T if transposed else gamma[3]
        monic = -I * last_gamma * kinetic
        constant = monic.subs(t, 0)
        equal(monic, t * eye(4) + constant)
        quotient = zeros(4, 1)
        remainder = zeros(4, 1)
        for n, vector in enumerate(coefficients):
            remainder += (-constant)**n * vector
            for j in range(n):
                quotient += t**(n - 1 - j) * (-constant)**j * vector
        equal(polynomial, monic * quotient + remainder)
        assert remainder.subs({k1: 0, k2: 0, k3: 0, spectator: 0}) == Matrix([1, 0, 0, 2])
        assert quotient != zeros(4, 1)
    print("Dirac division: exact degree-four formula, both transpose directions, nonzero remainder.")


def module_embedding_certificates():
    p = Matrix(symbols("p1:5"))
    z = p.dot(p)
    maxwell = z * eye(4) - p * p.T
    dirac = I * slash(p)
    vector = Matrix([1 + p[0], p[1] * p[2], 2 - p[3], p[0] + p[2]])

    equal(maxwell * p, zeros(4, 1))
    equal(p.T * maxwell, zeros(1, 4))
    equal(wedge(p, maxwell * vector), z * wedge(p, vector))
    equal(dirac * dirac, -z * eye(4))
    equal(dirac * (dirac * vector), -z * vector)

    # The scalar component of the Maxwell embedding must not be discarded:
    # p has zero exterior component but p dot p is the nonzero polynomial z.
    equal(wedge(p, p), zeros(6, 1))
    equal(p.dot(p), z)
    assert z != 0

    # Its exterior component is needed too. This transverse vector has a
    # nonzero exterior image modulo p^2 and so is not a Maxwell equation.
    transverse = Matrix([-p[1], p[0], 0, 0])
    equal(p.dot(transverse), 0)
    exterior_component = wedge(p, transverse)[0]
    assert groebner([z], p[3], p[2], p[1], p[0]).reduce(exterior_component)[1] != 0

    # Reconstruct the kernel argument explicitly with arbitrary polynomial c:
    # a=z*c+p*f, p dot a=0 fixes f=-p dot c and gives a=T*c.
    scalar = -p.dot(vector)
    reconstructed = z * vector + p * scalar
    equal(p.dot(reconstructed), 0)
    equal(reconstructed, maxwell * vector)
    print("Maxwell/Dirac module maps: exact identities; both Maxwell components are necessary.")


def third_momentum_regular_control():
    p = Matrix(symbols("p1:5"))
    q = Matrix(symbols("q1:5"))
    r = -p - q
    zp, zq, zr = p.dot(p), q.dot(q), r.dot(r)
    basis = groebner([zp, zq], *(tuple(p) + tuple(q)), extension=I)
    remainder = basis.reduce(zr)[1]
    equal(remainder, 2 * p.dot(q))
    assert remainder != 0

    t = symbols("t")
    p_null = Matrix([t, I * t, 0, 0])
    q_null = Matrix([t, -I * t, 0, 0])
    equal(p_null.dot(p_null), 0)
    equal(q_null.dot(q_null), 0)
    equal((-p_null - q_null).dot(-p_null - q_null), 4 * t**2)

    # Negative control: replacing r=-p-q by r=p destroys regularity.
    # On the p^2 quotient, d(p)e_1 is nonzero and is killed by d(p).
    e1 = eye(4)[:, 0]
    dirac_p = I * slash(p)
    kernel_vector = dirac_p * e1
    assert kernel_vector != zeros(4, 1)
    equal(dirac_p * kernel_vector, -zp * e1)
    assert all(basis.reduce(value)[1] == 0 for value in dirac_p * kernel_vector)
    assert any(basis.reduce(value)[1] != 0 for value in kernel_vector)
    print("Third momentum: (p+q)^2=2 p dot q in the joint quotient, with exact nonzero null-pair control.")


def mixed_syzygy_sign():
    p = Matrix([1, 2, 0, 1])
    k = Matrix([2, -1, 1, 0])
    maxwell = p.dot(p) * eye(4) - p * p.T
    dirac = I * slash(k)
    coefficient = Matrix([[1, 2, 0, -1], [0, 1, 3, 2], [2, 0, 1, 1], [1, -2, 0, 3]])
    gauge_row = Matrix([[1, -1, 2, 3]])
    first = p * gauge_row + coefficient * dirac
    second = -maxwell * coefficient
    equal(maxwell * first + second * dirac, zeros(4))

    wrong_sign = maxwell * first - second * dirac
    assert wrong_sign != zeros(4)
    equal(wrong_sign, 2 * maxwell * coefficient * dirac)
    print("Mixed symmetry: gauge plus equation-trivial pair cancels; reversing its sign fails.")


def omitted_gauge_source_counterexample():
    """Gauge-breaking S4 modification, not a defect of the fixed gauge action."""
    x0, xp, xm = symbols("x0 xp xm")
    q_plus, q_minus = I - 1, -I - 1
    equal(q_plus * q_minus, 2)
    assert q_plus != 0 and q_minus != 0
    pure_gauge = Matrix([q_plus, 0, 0, 0])
    opposite = Matrix([q_minus, 0, 0, 0])
    plaquette = (opposite.T * pure_gauge)[0] * eye(4) - pure_gauge * opposite.T
    equal(plaquette * pure_gauge, zeros(4, 1))

    # At zero momentum the fixed link variation is -chi^T C gamma_mu xi.
    # Strip the ordered odd amplitudes from these two spinor polarizations.
    chi = eye(4)[:, 0]
    parameter = -I * eye(4)[:, 2]
    equal((chi.T * charge * gamma[0] * parameter)[0], 1)

    variation_per_site = 0
    for site in range(4):
        field = x0 + q_plus * xp * I**site + q_minus * xm * (-I)**site
        variation_per_site += -field**3
    # This is (1/4) sum_x delta(A_1^4), with delta A_1=-1.
    coefficient = Poly(expand(variation_per_site), x0, xp, xm).coeff_monomial(x0 * xp * xm)
    equal(coefficient, -48)
    assert coefficient != 0
    print("Omitted gauge-source control: pure-gauge/soft external legs give the exact coefficient -48.")


if __name__ == "__main__":
    clifford_and_convergent_division()
    module_embedding_certificates()
    third_momentum_regular_control()
    mixed_syzygy_sign()
    omitted_gauge_source_counterexample()
    print("All exact soft-factorization certificates and negative controls passed.")
