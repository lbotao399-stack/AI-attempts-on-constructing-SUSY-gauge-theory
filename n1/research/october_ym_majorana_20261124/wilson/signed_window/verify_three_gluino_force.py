"""Check the coincident Fierz cancellation and a nonzero first lattice hopping term."""

from itertools import combinations_with_replacement, permutations

from sympy import I, Matrix, eye, kronecker_product, zeros
from sympy.physics.matrices import msigma


def main():
    gamma = [kronecker_product(msigma(3), eye(2))]
    gamma.extend(kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3))
    charge = gamma[0] * gamma[2]
    assert charge.T == -charge
    assert all((charge * blade).T == charge * blade for blade in gamma)

    basis = [eye(4)[:, j] for j in range(4)]

    def symmetric_hop(spinors, momenta, order):
        result = zeros(4, 1)
        for i, j, k in permutations(range(3)):
            for mu, blade in enumerate(gamma):
                if order == 0:
                    pair = (spinors[j].T * charge * blade * spinors[k])[0]
                else:
                    pair = -I * momenta[k][mu] * (spinors[j].T * charge * spinors[k])[0]
                result += 2 * pair * blade * spinors[i]
        return result

    for positions in combinations_with_replacement(range(4), 3):
        assert symmetric_hop([basis[j] for j in positions], (), 0) == zeros(4, 1)

    chirality = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    momentum = (I, 0, 0, 1)
    opposite = (I, 0, 0, -1)

    def slash(p):
        return sum((coefficient * blade for coefficient, blade in zip(p, gamma)), zeros(4))

    def left_spinor(p):
        solutions = Matrix.vstack(slash(p), chirality + eye(4)).nullspace()
        assert len(solutions) == 1
        return solutions[0]

    u, v = left_spinor(momentum), left_spinor(opposite)
    scalar = (u.T * charge * v)[0]
    assert scalar != 0
    expected = -4 * I * scalar * (slash(opposite) - slash(momentum)) * u
    assert expected != zeros(4, 1)
    first = symmetric_hop([u, u, v], [momentum, momentum, opposite], 1)
    assert first == expected
    print("80 coincident vector-cubic tensor entries vanish; first on-shell hopping amplitude is", list(first))


if __name__ == "__main__":
    main()
