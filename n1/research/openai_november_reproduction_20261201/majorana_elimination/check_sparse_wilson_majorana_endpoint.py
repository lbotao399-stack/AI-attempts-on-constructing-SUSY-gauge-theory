"""Exact checks of the signed Schur reduction, including singular native coefficients."""
from functools import cache
from itertools import combinations

import sympy as sp


def pfaffian(matrix):
    assert matrix == -matrix.T

    @cache
    def minor(slots):
        if not slots:
            return sp.Integer(1)
        i, rest = slots[0], slots[1:]
        return sp.expand_complex(sum(
            (-1)**k * matrix[i, j] * minor(rest[:k] + rest[k+1:])
            for k, j in enumerate(rest) if matrix[i, j] != 0
        )).expand()

    return minor(tuple(range(matrix.rows)))


def source_blade(physical, rows):
    """Coefficient of all generators in the negative Gaussian times ordered rows."""
    total = 0
    for used in combinations(range(physical.rows), rows.rows):
        coeff = rows[:, used].det()
        if coeff == 0:
            continue
        rest = tuple(i for i in range(physical.rows) if i not in used)
        inversions = sum(i > j for i in rest for j in used)
        total += (-1)**(inversions + len(rest)//2) * coeff * pfaffian(physical[rest, rest])
    return total


def bordered(matrix, coupling, bottom):
    return matrix.row_join(coupling).col_join((-coupling.T).row_join(bottom))


def fixture(value):
    pair = sp.Matrix([[0, 1], [-1, 0]])
    spin_charge = sp.diag(*([pair] * 4))
    chirality = sp.diag(1, 1, -1, -1, 1, 1, -1, -1)
    charge = spin_charge * chirality
    mix = sp.Matrix([[1, 0, 0, 0], [1, 1, 0, 0], [1, -1, 1, 0], [0, 1, 1, 1]])
    h = sp.kronecker_product(mix * sp.diag(value, 2, -3, 5) * mix.T, sp.eye(2))
    return h, spin_charge, charge, chirality


def check():
    identity = sp.eye(8)
    words = [identity[:0, :], identity[[0, 1], :], identity[[1, 0], :],
             identity[[1, 1], :], identity[[7, 3, 2, 0], :], identity]
    words.append(sp.Matrix.vstack(identity[0, :] + identity[7, :], identity[2, :] - identity[1, :]))
    readings = 0
    signs, phases = set(), set()
    for value in (-2, 0, 1):
        h, spin_charge, charge, chirality = fixture(value)
        physical = spin_charge * h
        assert physical == -(charge * chirality * h).T
        assert pfaffian(sp.I * spin_charge) == pfaffian(charge)
        native = [source_blade(physical, rows) for rows in words]
        assert native[0] == -30 * value
        assert native[1] == -native[2] and native[3] == 0 and native[5] == 1
        if value == 0:
            assert h.nullspace() and native[1] != 0
        signs.add(sp.sign(native[0]))
        for weights in ((sp.Rational(1, 2), 0), (1, sp.Rational(2, 3)), (0, 0)):
            if value == 0 and not any(weights):
                continue  # H+iP would be singular and is outside this identity's hypotheses.
            active = [i for i in range(8) if weights[i//4]]
            j = sp.diag(*(weights[i//4] for i in range(8)))[:, active]
            b = sp.I * spin_charge[active, active]
            reference = physical + j * b * j.T
            reference_pf = pfaffian(reference)
            assert reference_pf
            phases.add(sp.sign(sp.im(reference_pf)))
            inverse = reference.inv().applyfunc(sp.cancel)
            defect = (-b.inv() + j.T * inverse * j).applyfunc(sp.cancel)
            normalization = pfaffian(-b.inv())
            for rows, expected in zip(words, native):
                border = bordered(defect, j.T * inverse * rows.T, rows * inverse * rows.T)
                reduced = reference_pf * pfaffian(border.applyfunc(sp.cancel)) / normalization
                assert sp.cancel(reduced - expected) == 0
                assert pfaffian(bordered(physical, rows.T, sp.zeros(rows.rows))) == expected
                readings += 1
    assert signs == {-1, 0, 1} and {-1, 1} <= phases
    print(f"{readings} exact ordered source reductions; both signs, one zero pair, full saturation")


if __name__ == "__main__":
    check()
