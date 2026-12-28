#!/usr/bin/env python3
"""Check the rational margins and local algebra in gap_overlap_action_dec28.md.

The analytic Fourier, form and source estimates require the written proof.
This program checks no continuum limit and does not change the ledger.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def constants():
    # Classical rational bounds for pi. Only strict margins are used.
    lo, hi = Q(314159, 100000), Q(22, 7)
    f = Q("0.016667")
    eps = Q(1, 60)
    a = 3 * eps / 2
    require(f / 4 - (f / 4) ** 3 / 6 > Q(1, 240), "fundamental cap")
    require(6 * f**2 < Q(".041") ** 2, "corner cap")
    require(8 * lo**2 / 3 > Q("5.13") ** 2, "Talenti constant")
    require(hi**2 / 24 + Q(1, 6) < Q(".6"), "cube Fourier error")
    require(1 / Q("5.13") + Q(".6") < Q(".8"), "unweighted residual")
    require(18 * eps + 8 * a + 6 * f**2 / 8 <= Q(".501"), "operator floor")
    require(Q(".706") ** 2 < Q(".499"), "root lower bound")
    require(1 / (2 * Q("1.706") ** 2) < Q(".172"), "Taylor error")
    require(24 + 4 * a == Q("24.1"), "diagonal displacement")
    require(Q("1.1") * f**2 * Q("24.1") / 4 < Q(".00185"), "shift w")
    require(Q(".708") ** 2 > Q(1, 2), "root upper bound")
    require(11 * f**2 * Q("1.708") ** 2 / 4 < Q(".0025"), "shift M")
    require(12 * Q(".00185") + Q("2.2") * a**2 * 8 < Q(".034"), "square w")
    require(12 * Q(".0025") + 22 * (6 * f**2 / 64) < Q(".031"), "square M")
    require(Q("1.5") * Q(8, 3) == 4 and Q("1.5") * 6 == 9, "spin and variance")
    require(Q(".817") ** 2 > Q(2, 3), "leading coefficient")
    require(Q(".172") * 4 < Q(".69") and Q(".172") * 9 < Q("1.55"), "curvature")
    left = 1 - a / 2 - f * Q("24.1") / 16 - Q(".172") * 3 * Q(".034")
    right = Q(5, 16) + f / 32 + Q(".172") * 3 * Q(".031")
    require(left > Q(".944") and right < Q(".33"), "form")
    discarded = Q(".817") * Q("2.45") + Q(".33") * 6 * f
    discarded += Q(".69") * 12 * f + Q("1.55") * 18 * f
    require(Q("2.45") ** 2 > 6 and discarded < 3, "discarded plaquettes")
    require(Q(".817") * Q(".041") + Q("1.88") * Q(".041") ** 2 < Q(".037"),
            "maximum potential")
    b, d = Q("1.02") ** 2 + Q(".33") ** 2, 2 * Q("1.88") ** 2
    require(1 < b < Q("1.073") ** 2 < d, "orthogonal variance")
    require(Q(".817") > Q(".041") * (d - b), "positive derivative")
    require(Q(".817") + Q(".041") * Q("1.073") < Q(".862"), "potential pair")
    require(Q("7.65") ** 2 < 2 * Q("5.42") ** 2, "smaller potential")
    final = Q(".862") * Q("5.42") / Q("5.13") + Q(".6") * Q(".037")
    final += Q(".01") * Q(".8")
    require(final < Q(".944"), "exclusion margin")
    for norm, action, rounded, power in (
        ("5.42", "3.67", "3.65", "1.06"), ("7.65", "7.31", "7.29", "2.12")
    ):
        require((1 - f**2 / 48) * Q(norm) ** 2 / 8 > Q(action), "Wilson price")
        require(Q(".97") * 3 * Q(rounded) / hi**2 > Q(power), "power margin")
    print(f"Form coefficient > {float(left):.8f}, M coefficient < {float(right):.8f}")
    print(f"Contradiction margin = {Q('.944')-final} > 0")
    print("Wilson action > 3.67 or > 7.31, marked power margins 1.06 and 2.12")


def triple_signs():
    # Independently test the constant and singleton sign channels of the error.
    signs = tuple(product((-1, 1), repeat=2))
    for a in product(range(-4, 5), repeat=4):
        coeff = [sum(v * prod(s[j] for j in subset) for v, s in zip(a, signs))
                 for subset in ((), (0,), (1,), (0, 1))]
        require(sum(u*u for u in coeff) == 4 * sum(v*v for v in a), "Parseval")
        require(sum(u*u for u in coeff[1:3]) <= 4*sum(v*v for v in a)-coeff[0]**2,
                "sign variance")
    print("6,561 sign arrays passed")


def spin():
    # Gauss integer inputs. Exact binary arithmetic stays far below 2**53.
    pauli = (((0, 1), (1, 0)), ((0, -1j), (1j, 0)), ((1, 0), (0, -1)))
    seed = 21970017

    def draw():
        nonlocal seed
        seed = (1103515245 * seed + 12345) % 2**31
        return (seed >> 16) % 9 - 4

    for _ in range(8192):
        z = [[complex(draw(), draw()) for _ in range(3)] for _ in range(2)]
        gram = [[sum((v[i].conjugate()*v[j]).real for v in z)
                 for j in range(3)] for i in range(3)]
        norm2 = sum(gram[i][i] for i in range(3))
        gram2 = sum(u*u for row in gram for u in row)
        total = 0
        for matrix in pauli:
            for k in range(3):
                i, j = (k+1) % 3, (k+2) % 3
                val = sum(1j * matrix[s][t] *
                          (z[s][i].conjugate() * z[t][j] - z[s][j].conjugate() * z[t][i])
                          for s, t in product(range(2), repeat=2))
                require(val.imag == 0, "Hermitian generator")
                total += val.real**2
        require(total == 2*norm2**2 - 2*gram2, "spin-colour identity")
        require(3*total <= 4*norm2**2, "spin-colour bound")
    print("8,192 spin-colour arrays passed")


if __name__ == "__main__":
    constants()
    triple_signs()
    spin()
