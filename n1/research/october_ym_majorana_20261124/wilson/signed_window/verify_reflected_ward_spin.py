"""Exact Clifford checks for the three original Ward amplitudes at opposite spatial momenta."""

from sympy import I, Matrix, Rational, eye, factor, kronecker_product, rem, simplify, symbols, zeros
from sympy.physics.matrices import msigma


def main():
    gamma = [kronecker_product(msigma(3), eye(2))]
    gamma.extend(kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3))
    r, e, h, w = symbols("r e h w", real=True, nonzero=True)

    # All entries used below are polynomials in w times a power of 1/h.
    def shell(expression):
        numerator, denominator = expression.cancel().as_numer_denom()
        assert not denominator.has(w)
        return factor(rem(numerator, w**2 + r**2 - h**2, w) / denominator)

    def zero_on_shell(matrix):
        assert matrix.applyfunc(shell) == zeros(*matrix.shape)

    pole = (eye(4) + (w * gamma[0] - I * r * gamma[0] * gamma[3]) / h) / 2
    zero_on_shell(pole * pole - pole)
    assert pole == pole.H and pole.trace() == 2

    field = zeros(4)
    field[0, 2] = -e
    field[2, 0] = e
    field[3, 2] = I * r
    field[2, 3] = -I * r
    divergence = (-(e + h), 0, 0, 0)
    mass, mixing, supercurrent = zeros(4), zeros(4), zeros(4)
    for a in range(4):
        for b in range(a + 1, 4):
            blade = gamma[a] * gamma[b]
            mass += field[a, b] * blade
            for mu in range(4):
                mixing += divergence[mu] * field[a, b] * (
                    int(mu == a) * gamma[b] - int(mu == b) * gamma[a]
                )
                supercurrent -= divergence[mu] * field[a, b] * blade * gamma[mu]
    d = e * (e + h)
    zero_on_shell(mixing - d * gamma[2])
    zero_on_shell(mass * pole - gamma[2] * ((e + h) * gamma[0] - w * eye(4)) * pole)
    zero_on_shell((d * (supercurrent - w * mass) - (e**2 - r**2) * mixing) * pole)
    operators = (mass, mixing)
    gram = Matrix([[(pole * x.H * y).trace() / 2 for y in operators] for x in operators])
    assert shell(gram.det() - d**2 * r**2 * (1 + e / h)**2) == 0

    c = symbols("c", real=True)
    b = 2 - c
    energy_cosh = (1 + b**2 + 1 - c**2) / (2 * b)
    assert simplify(b - energy_cosh - (1 - c)**2 / b) == 0
    first, second = Rational(4, 5), Rational(12, 13)
    assert ((1 - c)**2 / b).subs(c, first) != ((1 - c)**2 / b).subs(c, second)
    print("All three original lattice Ward spin amplitudes and the two-shell rank passed.")


if __name__ == "__main__":
    main()
