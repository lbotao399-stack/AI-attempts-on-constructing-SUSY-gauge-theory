"""Exact finite charge-symmetric Pfaffian and island elimination checks."""

from functools import lru_cache

import sympy as sp


def pf(matrix):
    @lru_cache(None)
    def paired(indices):
        if not indices:
            return sp.Integer(1)
        result = 0
        for position in range(1, len(indices)):
            item = matrix[indices[0], indices[position]]
            if item:
                remaining = indices[1:position] + indices[position+1:]
                result += (-1)**(position+1)*item*paired(remaining)
        return result

    assert matrix.T == -matrix
    return paired(tuple(range(matrix.rows)))


def normalized_pf(charge, operator):
    return pf(charge*operator)/pf(charge)


def check_defect_lift():
    m = 3
    e = sp.Matrix([[0, 1], [-1, 0]])
    zero = sp.zeros(2)
    charge4 = zero.row_join(e).col_join(e.row_join(zero))
    gamma = sp.diag(1, 1, -1, -1)
    chirality = zero.row_join(sp.eye(2)).col_join(sp.eye(2).row_join(zero))
    charge = sp.kronecker_product(sp.eye(m), charge4)
    chiral = sp.kronecker_product(sp.eye(m), chirality)
    w = sp.Matrix([[4, -1, 0], [-1, 5, -1], [0, -1, 4]])
    a = sp.Matrix([[0, 1, 0], [-1, 0, 1], [0, -1, 0]])
    original = sp.kronecker_product(w-sp.eye(m), sp.eye(4)) + sp.kronecker_product(a, gamma)
    assert original.T*charge == charge*original
    assert original.T == chiral*original*chiral
    cols = [0, 1, 2, 3, 8, 9, 10, 11]
    basis = sp.eye(4*m)[:, cols]
    square_root = sp.diag(1, 1, 1, 1, 2, 2, 2, 2)
    lift = basis*square_root**2*basis.T
    lifted = original + lift
    inverse = lifted.inv()
    charge_low = basis.T*charge*basis
    t = sp.eye(len(cols))-square_root*basis.T*inverse*basis*square_root
    x = inverse*basis*square_root
    ratio = normalized_pf(charge, original)/normalized_pf(charge, lifted)
    assert ratio == normalized_pf(charge_low, t)
    assert original.inv()*charge.inv() == inverse*charge.inv()+x*t.inv()*charge_low.inv()*x.T
    first = list(range(4))
    second = list(range(4, 8))
    a11 = t.extract(first, first)
    a12 = t.extract(first, second)
    a21 = t.extract(second, first)
    a22 = t.extract(second, second)
    reduced = a22-a21*a11.inv()*a12
    product = normalized_pf(charge4, a11)*normalized_pf(charge4, reduced)
    assert ratio == product
    print(f"Exact full Wick covariance and two-island Pfaffian ratio {ratio}.")


def check_parity_despite_open_gaps():
    charge_pair = sp.Matrix([[0, 1], [-1, 0]])
    negative = -sp.eye(2)
    assert normalized_pf(charge_pair, negative) == -1
    charge = sp.diag(charge_pair, charge_pair)
    assert normalized_pf(charge, sp.diag(negative, negative)) == 1
    print("Two individually negative, unit-gap charge pairs have positive total orientation.")


if __name__ == "__main__":
    check_defect_lift()
    check_parity_despite_open_gaps()
