"""Exact finite checks for the three-color Wilson EOM two-source calculation."""

from itertools import combinations, permutations, product
from math import prod

import sympy as sp


def parity(order):
    inversions = sum(a > b for i, a in enumerate(order) for b in order[i + 1 :])
    return (-1) ** inversions


def pfaffian(form):
    if not form.rows:
        return sp.Integer(1)
    indices = list(range(1, form.rows))
    return sum(
        (-1) ** (j + 1) * form[0, j]
        * pfaffian(form.extract([i for i in indices if i != j],
                                [i for i in indices if i != j]))
        for j in indices if form[0, j] != 0
    )


def check_undivided_sign():
    # Top exterior coefficient of six actual linear rows times exp(-chi M chi/2).
    # The comparison uses polynomial expressions only, also at a singular M.
    b = sp.eye(6).row_join(sp.Matrix([[1, 2], [2, -1], [1, 1],
                                     [-1, 0], [0, 1], [3, 0]]))
    basis = sp.eye(8)
    basis[0, 6], basis[5, 1], basis[7, 2] = 2, -3, 1
    for last in [0, 5]:
        diagonal = sp.diag(*(sp.Matrix([[0, x], [-x, 0]]) for x in [1, -2, 3, last]))
        m = basis * diagonal * basis.T
        rows = b * m
        numerator = 0
        for selected in combinations(range(8), 6):
            other = tuple(i for i in range(8) if i not in selected)
            numerator += (parity(selected + other) * rows[:, selected].det()
                          * pfaffian(-m.extract(other, other)))
        expected = pfaffian(-b * m * b.T) * pfaffian(-m)
        assert numerator == expected
        assert (numerator != 0) == (last != 0)
    print("undivided six-row Grassmann coefficient: nonsingular and singular checks pass")


IDENT = sp.eye(4)
identity2 = sp.eye(2)
x_pauli = sp.Matrix([[0, 1], [1, 0]])
y_pauli = sp.Matrix([[0, -sp.I], [sp.I, 0]])
z_pauli = sp.diag(1, -1)
gamma = [sp.kronecker_product(z_pauli, identity2)]
gamma += [sp.kronecker_product(x_pauli, axis) for axis in [x_pauli, y_pauli, z_pauli]]
charge = gamma[2]


def check_color_wick():
    # Rational adjoint of the unit quaternion (1,2,3,4)/sqrt(30).
    u = sp.Matrix([2, 3, 4])
    skew = sp.Matrix([[0, -4, 3], [4, 0, -2], [-3, 2, 0]])
    adjoint = ((1 - u.dot(u)) * sp.eye(3) + 2 * u * u.T + 2 * skew) / 30
    assert adjoint.T * adjoint == sp.eye(3) and adjoint.det() == 1
    dense = sp.Matrix([[3, -1, 2, 0], [2, 5, 1, -1],
                       [1, 3, -2, 2], [4, 1, -3, 1]])
    colors = list(permutations(range(3)))
    for spin, color in [(dense, adjoint), (dense, -adjoint),
                        (-(IDENT - gamma[1]) / 2, adjoint)]:
        left, right = (0, 1, 3), (1, 2, 0)
        moment = 0
        for a, b in product(colors, repeat=2):
            # Each epsilon term has distinct colors. The within-endpoint
            # covariance delta_ab times the skew spin block therefore vanishes.
            cross = sp.Matrix(3, 3, lambda i, j:
                              spin[left[i], right[j]] * color[a[i], b[j]])
            reverse = cross[:, ::-1]  # reverse-bar Grassmann ordering
            form = sp.zeros(6)
            form[:3, 3:] = reverse
            form[3:, :3] = -reverse.T
            term = pfaffian(form)
            assert term == cross.det()
            moment += parity(a) * parity(b) * term
        sym = sum(prod(spin[left[i], right[p[i]]] for i in range(3))
                  for p in colors) / 6
        assert moment / 36 == color.det() * sym
        if spin == dense:
            assert sym != 0
    print("six-row Wick sign, symmetric mixed indices, color determinant and seam: pass")


def tensor(a, b, c):
    return sp.kronecker_product(*[sp.SparseMatrix(component) for component in (a, b, c)])


def check_rotated_stencil():
    for i, a in enumerate(gamma):
        assert a.T * charge == -charge * a
        for j, b in enumerate(gamma):
            assert a * b + b * a == (2 * IDENT if i == j else sp.zeros(4))
    assert charge.T == -charge
    half_cos, half_sin = sp.Rational(4, 5), sp.Rational(3, 5)
    spin = half_cos * IDENT + half_sin * gamma[1] * gamma[0]
    cos, sin = half_cos**2 - half_sin**2, 2 * half_cos * half_sin
    rotation = sp.eye(4)
    rotation[:2, :2] = sp.Matrix([[cos, -sin], [sin, cos]])
    assert spin.H * spin == IDENT and spin.T * charge * spin == charge
    for i, g in enumerate(gamma):
        assert spin * g * spin.H == sum((rotation[j, i] * gamma[j]
                                        for j in range(4)), sp.zeros(4))

    spin3 = tensor(spin, spin, spin)
    unit = tensor(IDENT, IDENT, IDENT)
    constant_bonds = sp.zeros(64)
    linear = []
    cubic = []
    for g in gamma:
        plus = -(IDENT - g) / 2
        minus = -(IDENT + g) / 2
        kp, km = tensor(plus, plus, plus), tensor(minus, minus, minus)
        constant_bonds += kp + km
        one = tensor(g, IDENT, IDENT) + tensor(IDENT, g, IDENT) + tensor(IDENT, IDENT, g)
        three = tensor(g, g, g)
        even = tensor(IDENT, g, g) + tensor(g, IDENT, g) + tensor(g, g, IDENT)
        assert kp + km == -(unit + even) / 4
        assert kp - km == (one + three) / 4
        linear.append(one)
        cubic.append(three)
    # At a quadratic source y_i^2, with x=0, the Taylor remainder of
    # the divided stencil is exactly a (Kplus+Kminus). Mixed quadratics vanish.
    assert spin3 * constant_bonds * spin3.H == constant_bonds
    for i, op in enumerate(linear):
        assert spin3 * op * spin3.H == sum((rotation[j, i] * linear[j]
                                           for j in range(4)), sp.zeros(64))

    # The isotropic trace of sum e_i^tensor4 in dimension four has factor 1/6.
    # All traces of the residual vanish by symmetry and the contraction below.
    def harmonic(i, j, k, ell):
        delta = lambda a, b: int(a == b)
        isotropic = (delta(i, j) * delta(k, ell) + delta(i, k) * delta(j, ell)
                     + delta(i, ell) * delta(j, k))
        return int(i == j == k == ell) - sp.Rational(isotropic, 6)

    for i, j in product(range(4), repeat=2):
        assert sum(harmonic(i, j, k, k) for k in range(4)) == 0

    s = sp.Matrix([1, 0, 0, 0])
    assert gamma[0] * s == s
    state = tensor(s, s, s)
    rotated = spin3 * state
    momentum = rotation[:, 0]
    combine = lambda ops: sum((p * op for p, op in zip(momentum, ops)), sp.zeros(64))
    before = (state.H * cubic[0] * state)[0]
    after = (rotated.H * combine(cubic) * rotated)[0]
    assert before == 1 and after == cos**4 + sin**4
    assert (rotated.H * combine(linear) * rotated)[0] == (state.H * linear[0] * state)[0] == 3
    assert after - before == -sp.Rational(56448, 390625)
    defect = (after - before) / 4
    assert defect == -sp.Rational(14112, 390625)
    print(f"full Clifford stencil, Spin lift (4/5,3/5), harmonic trace: pass; jet shift {defect}")

    # Canonical pair dimension 15: the surviving contact after degree-10
    # Taylor subtraction has order 11. Test on (u dot (y-x))^11.
    order11 = sum((p**11 * (one + three) / 4 for p, one, three in
                   zip(momentum, linear, cubic)), sp.zeros(64))
    canonical_shift = (rotated.H * order11 * rotated)[0] - (3 + before) / 4
    assert canonical_shift == -sp.Rational(23800085496826128, 59604644775390625)
    print(f"canonical eleventh-order polarized monomial shift: {canonical_shift}")


if __name__ == "__main__":
    check_undivided_sign()
    check_color_wick()
    check_rotated_stencil()
