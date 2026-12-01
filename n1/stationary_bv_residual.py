"""Exact off-stationary BV chain-rule certificate in a rigid SU(2) toy.

Fine even fields: x in R^3. Odd variables: x*, v*, c (three of each).
The even rigid antifields c* are unblocked. B=diag(1,2,3), Gaussian
precision 6. The fine antifield inserted in S is x*+B^T v*.

Convention: half(S,S)=sum (S right-derivative field)*(left-derivative
antifield S), and the left BV differential is s=(S, .). For even S,
s(field)=(-1)^parity(field)*left-derivative(antifield) S. Therefore
S=.5*x^2+x* dot (x cross c)+.5*c* dot (c cross c) encodes
sx=x cross c and sc=-.5*c cross c. The opposite ghost-antifield sign
is an explicit failing control, not a second convention.

This is a finite-dimensional graded algebra check, not an SYM evaluation,
a positivity theorem, or a numerical bound for quantum expectations.
"""

from itertools import permutations

from sympy import Rational, expand, symbols


class Exterior:
    def __init__(self, terms=None):
        self.terms = {}
        for mask, value in (terms or {}).items():
            value = expand(value)
            if value != 0:
                self.terms[mask] = value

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
        for left, value_left in self.terms.items():
            for right, value_right in other.terms.items():
                if left & right:
                    continue
                crossings = 0
                remaining = left
                while remaining:
                    bit = remaining & -remaining
                    crossings += (right & (bit - 1)).bit_count()
                    remaining ^= bit
                mask = left | right
                result[mask] = result.get(mask, 0) + (-1) ** crossings * value_left * value_right
        return Exterior(result)

    __rmul__ = __mul__

    def derivative_even(self, variable):
        return Exterior({mask: value.diff(variable) for mask, value in self.terms.items()})

    def derivative_odd_left(self, index):
        result = {}
        bit = 1 << index
        for mask, value in self.terms.items():
            if mask & bit:
                result[mask ^ bit] = (-1) ** (mask & (bit - 1)).bit_count() * value
        return Exterior(result)

    def derivative_odd_right(self, index):
        result = {}
        bit = 1 << index
        for mask, value in self.terms.items():
            if mask & bit:
                result[mask ^ bit] = (-1) ** (mask >> (index + 1)).bit_count() * value
        return Exterior(result)

    def substitute_scalar(self, variable, value):
        return Exterior({mask: coefficient.subs(variable, value) for mask, coefficient in self.terms.items()})


def equal(left, right, label):
    if not isinstance(left, Exterior):
        left = Exterior.scalar(left)
    if not isinstance(right, Exterior):
        right = Exterior.scalar(right)
    difference = left - right
    assert not difference.terms, (label, difference.terms)


def sign(order):
    return (-1) ** sum(order[i] > order[j] for i in range(3) for j in range(i + 1, 3))


def cross(left, right):
    result = [Exterior() for _ in range(3)]
    for i, j, k in permutations(range(3)):
        result[i] += sign((i, j, k)) * left[j] * right[k]
    return result


def dot(left, right):
    return sum((left[i] * right[i] for i in range(3)), Exterior())


def main():
    v = symbols("v0:3")
    cstar = symbols("cstar0:3")
    s = symbols("s")
    xstar = [Exterior.generator(i) for i in range(3)]
    vstar = [Exterior.generator(3 + i) for i in range(3)]
    ghost = [Exterior.generator(6 + i) for i in range(3)]
    block = (1, 2, 3)
    hessian = tuple(1 + 6 * value ** 2 for value in block)
    shifted_star = [xstar[i] + block[i] * vstar[i] for i in range(3)]

    def fine_action(fields, ghost_antifield_sign=1):
        return (
            Rational(1, 2) * dot(fields, fields)
            + dot(shifted_star, cross(fields, ghost))
            + ghost_antifield_sign * Rational(1, 2) * dot([Exterior.scalar(value) for value in cstar], cross(ghost, ghost))
        )

    def fine_gradient(fields):
        result = list(fields)
        for j in range(3):
            for i, middle, k in permutations(range(3)):
                if middle == j:
                    result[j] += sign((i, j, k)) * shifted_star[i] * ghost[k]
        return result

    def frozen_ghost_right(fields, index):
        # Differentiate before inserting the field-dependent approximate lift.
        result = Exterior()
        for i, j, k in permutations(range(3)):
            if k == index:
                result += sign((i, j, k)) * shifted_star[i] * fields[j]
        ghost_part = Rational(1, 2) * dot(
            [Exterior.scalar(value) for value in cstar], cross(ghost, ghost)
        )
        return result + ghost_part.derivative_odd_right(6 + index)

    def frozen_antighost_left(index):
        return Rational(1, 2) * cross(ghost, ghost)[index]

    def total_action(fields):
        differences = [Exterior.scalar(v[i]) - block[i] * fields[i] for i in range(3)]
        return fine_action(fields) + 3 * dot(differences, differences)

    x = symbols("x0:3")
    independent_fields = [Exterior.scalar(value) for value in x]
    fine = fine_action(independent_fields)
    fine_cme = sum((
        fine.derivative_even(x[i]) * fine.derivative_odd_left(i)
        + fine.derivative_odd_right(6 + i) * fine.derivative_even(cstar[i])
        for i in range(3)
    ), Exterior())
    equal(fine_cme, 0, "fine classical master equation")
    wrong_ghost_action = fine_action(independent_fields, ghost_antifield_sign=-1)
    wrong_ghost_sign_cme = sum((
        wrong_ghost_action.derivative_even(x[i]) * wrong_ghost_action.derivative_odd_left(i)
        + wrong_ghost_action.derivative_odd_right(6 + i) * wrong_ghost_action.derivative_even(cstar[i])
        for i in range(3)
    ), Exterior())
    assert expand(wrong_ghost_sign_cme.terms[1 | (1 << 6) | (1 << 7)] + 2 * x[1]) == 0
    wrong_ghost_orientation = sum((
        fine.derivative_even(x[i]) * fine.derivative_odd_left(i)
        + fine.derivative_odd_left(6 + i) * fine.derivative_even(cstar[i])
        for i in range(3)
    ), Exterior())
    assert wrong_ghost_orientation.terms

    source = fine_gradient([Exterior() for _ in range(3)])
    exact_lift = [
        (Exterior.scalar(6 * block[i] * v[i]) - source[i]) * Rational(1, hessian[i])
        for i in range(3)
    ]
    approximate = [s * field for field in exact_lift]
    action = total_action(approximate)
    fine_euler = fine_gradient(approximate)
    residual = [
        fine_euler[i] - 6 * block[i] * (Exterior.scalar(v[i]) - block[i] * approximate[i])
        for i in range(3)
    ]
    for i in range(3):
        equal(residual[i], (s - 1) * (Exterior.scalar(6 * block[i] * v[i]) - source[i]), "stationarity residual")

    frozen_field = [6 * (Exterior.scalar(v[i]) - block[i] * approximate[i]) for i in range(3)]
    frozen_antifield = [block[i] * cross(approximate, ghost)[i] for i in range(3)]
    frozen_field += [frozen_ghost_right(approximate, i) for i in range(3)]
    frozen_antifield += [frozen_antighost_left(i) for i in range(3)]

    chain_field = []
    chain_antifield = []
    full_field = []
    full_antifield = []
    for i in range(3):
        chain_field.append(sum((residual[j] * approximate[j].derivative_even(v[i]) for j in range(3)), Exterior()))
        chain_antifield.append(sum((approximate[j].derivative_odd_left(3 + i) * residual[j] for j in range(3)), Exterior()))
        full_field.append(action.derivative_even(v[i]))
        full_antifield.append(action.derivative_odd_left(3 + i))
    for i in range(3):
        chain_field.append(sum((residual[j] * approximate[j].derivative_odd_right(6 + i) for j in range(3)), Exterior()))
        chain_antifield.append(sum((approximate[j].derivative_even(cstar[i]) * residual[j] for j in range(3)), Exterior()))
        full_field.append(action.derivative_odd_right(6 + i))
        full_antifield.append(action.derivative_even(cstar[i]))

    for i in range(6):
        equal(full_field[i], frozen_field[i] + chain_field[i], "right chain rule")
        equal(full_antifield[i], frozen_antifield[i] + chain_antifield[i], "left chain rule")

    coarse_cme = dot(full_field[:3], full_antifield[:3]) + dot(full_field[3:], full_antifield[3:])
    frozen_cme = dot(frozen_field[:3], frozen_antifield[:3]) + dot(frozen_field[3:], frozen_antifield[3:])
    fine_remainder = -dot(residual, cross(approximate, ghost))
    equal(frozen_cme, fine_remainder, "frozen CME equals fine CME minus residual times fine BV vector field")

    cross_one = sum((frozen_field[i] * chain_antifield[i] for i in range(6)), Exterior())
    cross_two = sum((chain_field[i] * frozen_antifield[i] for i in range(6)), Exterior())
    quadratic = sum((chain_field[i] * chain_antifield[i] for i in range(6)), Exterior())
    rhs = fine_remainder + cross_one + cross_two + quadratic
    equal(coarse_cme, rhs, "complete off-stationary residual formula")

    equal(coarse_cme.substitute_scalar(s, 1), 0, "stationary coarse CME")
    test_scale = Rational(3, 4)
    defect_test = coarse_cme.substitute_scalar(s, test_scale)
    quadratic_test = quadratic.substitute_scalar(s, test_scale)
    assert defect_test.terms
    assert quadratic_test.terms
    omission = (coarse_cme - (rhs - quadratic)).substitute_scalar(s, test_scale)
    equal(omission, quadratic_test, "omitting quadratic term")

    rigid_cross = sum((chain_field[i] * frozen_antifield[i] for i in range(3, 6)), Exterior())
    assert rigid_cross.substitute_scalar(s, test_scale).terms
    equal(
        (coarse_cme - (rhs - rigid_cross)).substitute_scalar(s, test_scale),
        rigid_cross.substitute_scalar(s, test_scale),
        "omitting unblocked rigid-ghost chain contribution",
    )

    # Display a concrete nonzero coefficient, with generator order documented above.
    mask = min(quadratic_test.terms)
    print("Fine rigid SU(2) CME: exact zero with +.5*c* dot (c cross c).")
    print("Negative ghost-antifield sign fails: [xstar0*c0*c1] half-CME coefficient is -2*x1.")
    print("Using left instead of right ghost derivative also fails.")
    print("Gaussian Hessian: diag(7,25,55); both complete chain rules passed in all six canonical slots.")
    print("Off-stationary formula: every exterior coefficient vanishes after exact subtraction, for symbolic s.")
    print("s=1: exact stationary coarse CME is zero.")
    print(f"s=3/4: coarse defect has {len(defect_test.terms)} nonzero exterior coefficients.")
    print(f"Omitting the quadratic chain term fails; its mask {mask} coefficient is {quadratic_test.terms[mask]}.")
    print("Omitting the unblocked rigid-ghost chain contribution also fails.")
    print("All exact stationary BV residual controls passed; this toy does not establish a SYM or quantum limit.")


if __name__ == "__main__":
    main()
