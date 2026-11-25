"""Exact four-dimensional Wilson half-Laplacian return sum and tail."""

from fractions import Fraction
from math import comb


def main():
    last = 128
    one_axis = [comb(2 * k, k) for k in range(last + 1)]
    returns = one_axis
    for dimension in range(2, 5):
        returns = [
            sum(
                comb(2 * k, 2 * j) * one_axis[j] * returns[k - j]
                for j in range(k + 1)
            )
            for k in range(last + 1)
        ]
        assert returns[1] == 2 * dimension

    partial = sum(
        Fraction(number, 4 * 8 ** (2 * k)) for k, number in enumerate(returns)
    )
    upper = partial + Fraction(10, 32 * last)
    assert Fraction(309473, 10**6) < partial < Fraction(309474, 10**6)
    assert upper < Fraction(311915, 10**6) < Fraction(5, 16)
    assert Fraction(5, 16) < Fraction(14, 25) ** 2
    print("128 return orders checked; 2 G4(0) < 311915/1000000 < 5/16.")


if __name__ == "__main__":
    main()
