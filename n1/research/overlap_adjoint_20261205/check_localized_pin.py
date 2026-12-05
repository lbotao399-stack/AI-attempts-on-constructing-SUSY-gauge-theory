"""Exact local mass identities on a finite Majorana matrix with an incoming kernel."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

import sympy as sp


helpers = run_path(str(Path(__file__).with_name("check_microscopic_replica.py")))
pfaffian = helpers["pfaffian"]
permutation_sign = helpers["permutation_sign"]


def majorana_double(matrix):
    doubled = sp.diag(matrix, matrix.T)
    order = (0, 3, 1, 4, 2, 5)
    return doubled.extract(order, order)


def wedge(left, right):
    result = {}
    for rows, coefficient in left.items():
        for columns, value in right.items():
            indices = rows + columns
            key = tuple(sorted(indices))
            if len(set(key)) == len(key):
                result[key] = result.get(key, 0) + permutation_sign(indices) * coefficient * value
    return result


def gaussian(matrix):
    return {inds: pfaffian(matrix.extract(inds, inds))
            for size in range(0, matrix.rows + 1, 2)
            for inds in combinations(range(matrix.rows), size)}


def main():
    half = sp.Rational(1, 2)
    incoming = sp.Matrix([[half, -half, 0], [half, half, 0], [0, 0, 0]])
    projection = majorana_double(sp.diag(1, 0, 0))
    contact = sp.Rational(1, 4)
    lift = majorana_double(incoming) + contact * projection
    charge = sp.diag(*([sp.Matrix([[0, 1], [-1, 0]])] * 3))
    mass = sp.Rational(1, 7)
    weight = majorana_double(sp.diag(1, sp.Rational(1, 4), sp.Rational(1, 9)))
    root_inverse = majorana_double(sp.diag(1, 2, 3))
    pinned = lift + mass * weight
    assert lift.det() == 0 and pfaffian(charge * pinned) > 0
    ident = sp.eye(6)
    contraction = (ident + root_inverse * lift * root_inverse / mass).inv()
    assert contraction.T * contraction != contraction * contraction.T
    for mat in (contraction, ident - contraction):
        assert (ident - mat.T * mat).is_positive_semidefinite

    for permutation, singular in [((2, 0, 1), False), ((1, 0, 2), True)]:
        outgoing = majorana_double(incoming.extract(permutation, permutation)) + contact * projection
        difference = root_inverse * (outgoing - lift) * root_inverse
        assert (outgoing.det() == 0) == singular
        product = contraction * difference / mass
        assert outgoing.det() / pinned.det() == (ident - contraction + product).det()
        assert (outgoing + mass * weight).det() / pinned.det() == (ident + product).det()
        assert pfaffian(charge * outgoing) >= 0

    activity = sp.Rational(2, 11)
    weights = [weight, majorana_double(sp.diag(half, 1, half))]
    gas = gaussian(charge * lift)
    for local in weights:
        factor = {key: activity * value for key, value in gaussian(charge * mass * local).items()}
        factor[()] += 1
        gas = wedge(gas, factor)
    top = tuple(range(6))
    density = gas[top] - pfaffian(charge * lift)
    reference = sum(activity**len(selected) * pfaffian(charge * (
        lift + mass * sum(selected, sp.zeros(6))))
        for size in (1, 2) for selected in combinations(weights, size))
    assert density == reference > 0
    print("incoming nullity 2; nonnormal contraction and complement verified")
    print("pinned/unpinned determinant ratios verified for invertible and singular outputs")
    print("two-center Berezin excess in the original orientation =", density)


if __name__ == "__main__":
    main()
