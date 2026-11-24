"""Exact orthogonality, coherent contact and checkerboard signed examples."""

from itertools import product
import sympy as sp


def annihilators(count):
    identity = sp.eye(2)
    parity = sp.diag(1, -1)
    lower = sp.Matrix([[0, 1], [0, 0]])
    return [
        sp.kronecker_product(*([parity] * j + [lower] + [identity] * (count - j - 1)))
        for j in range(count)
    ]


def main():
    z = sp.symbols("z")
    for branch_count in [3, 27]:
        root_poly = sp.cyclotomic_poly(branch_count, z)
        for difference in range(branch_count):
            power_sum = sum(
                z ** ((difference * j) % branch_count) for j in range(branch_count)
            )
            assert sp.rem(power_sum, root_poly, z) == (
                branch_count if difference == 0 else 0
            )
        labels = range(branch_count)
        records = [
            {
                ((1, "+", l), (2, "-", (-l) % branch_count)),
                ((1, "-", (-l) % branch_count), (2, "+", l)),
                ((1, "3", 0), (2, "3", 0)),
            }
            for l in labels
        ]
        for i, j in product(labels, repeat=2):
            assert len(records[i] & records[j]) == 1 + 2 * (i == j)
    c = annihilators(4)
    for i, j, k, l in product(range(4), repeat=4):
        left = sp.trace((c[i] * c[j]).T * c[k] * c[l]) / 16
        assert left == sp.Rational(int(i == k and j == l) - int(i == l and j == k), 4)
    t = sp.Matrix([[10, 1, 5], [1, 10, -5], [5, -5, 10]])
    weights = [t[i, j] * t[j, k] * t[k, i] for i, j, k in product(range(3), repeat=3)]
    assert sum(weights) == sp.trace(t**3) == 5910
    assert sp.Rational(sum(abs(w) for w in weights), sum(weights)) == sp.Rational(
        207, 197
    )
    print(
        "PASS: physical 27-branch Fourier family, full invariant two-spin/color "
        "Gram matrix, normalized two-mode CAR contact, signed history variation."
    )


if __name__ == "__main__":
    main()
