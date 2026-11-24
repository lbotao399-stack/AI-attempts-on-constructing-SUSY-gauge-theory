"""Exact two-mode check of the Fock log norm, excitation identity and Wick contact."""
import sympy as sp


def annihilator(bit):
    result = sp.zeros(4)
    for state in range(4):
        if state & (1 << bit):
            sign = (-1) ** ((state & ((1 << bit) - 1)).bit_count())
            result[state ^ (1 << bit), state] = sign
    return result


def zero(matrix):
    return all(sp.simplify(x) == 0 for x in matrix)


def main():
    first, second = annihilator(0), annihilator(1)
    canonical = (first, second, first.T, second.T)
    shear = sp.eye(4) + first * second
    density = shear * sp.diag(6, 3, 2, 1) * shear.T
    largest = 4 + sp.sqrt(10)
    linear = sp.Matrix(4, 4, lambda i, j: sp.trace(
        canonical[i].T * density * canonical[j] * density.inv()) / 2)
    assert linear.is_symmetric()
    modes = []
    for eigenvalue in (largest / 2, largest / 3):
        (row,) = (linear - eigenvalue * sp.eye(4)).nullspace()
        operator = sum((c * s for c, s in zip(canonical, row)), sp.zeros(4))
        occupation = (operator.T * operator / row.dot(row)).applyfunc(sp.simplify)
        assert zero(occupation**2 - occupation)
        modes.append((eigenvalue, occupation))
    # Exponentiate the commuting excitation identity to check it algebraically.
    predicted = largest * sp.eye(4)
    for eigenvalue, occupation in modes:
        predicted *= sp.eye(4) + (1/eigenvalue - 1) * occupation
    assert zero(predicted - density)
    assert sp.simplify(largest**2 - 6 * modes[0][0] * modes[1][0]) == 0
    (vacuum,) = (density - largest * sp.eye(4)).nullspace()

    def mean(*operators):
        product = sp.eye(4)
        for operator in operators:
            product *= operator
        return sp.simplify((vacuum.T * product * vacuum)[0] / vacuum.dot(vacuum))

    for _, occupation in modes:
        assert mean(occupation) == 0
    a, b, c, d = first.T, first, second.T, second
    assert sp.simplify(mean(a, b, c, d) - mean(a, b)*mean(c, d)
                       + mean(a, c)*mean(b, d) - mean(a, d)*mean(b, c)) == 0
    # The middle cut of an ordered coincident monomial uses c F c*, not n F.
    for op in (first, second):
        value = sp.simplify((vacuum.T * op * density * op.T * vacuum)[0]
                            / (largest * vacuum.dot(vacuum)))
        assert value.is_positive
    print('Exact two-mode Fock norm 4+sqrt(10); excitation, vacuum Wick and coherent contacts passed')


if __name__ == '__main__':
    main()
