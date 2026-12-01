"""Exact integer/rational cell spectrum and mass thresholds for the first elimination."""
from fractions import Fraction
from itertools import permutations, product
from math import comb


def determinant(rows):
    total = 0
    for columns in permutations(range(len(rows))):
        inversions = sum(left > right for i, left in enumerate(columns) for right in columns[i+1:])
        value = (-1) ** inversions
        for i, j in enumerate(columns):
            value *= rows[i][j]
        total += value
    return total


def check():
    sites = tuple(product(range(3), repeat=4))
    origin = (0, 0, 0, 0)
    quotient = {}
    for site in sites:
        if site == origin:
            continue
        shell = sum(value != 0 for value in site)
        row = [0] * 4
        row[shell-1] = 8
        for axis in range(4):
            for step in (-1, 1):
                neighbor = list(site)
                neighbor[axis] = (neighbor[axis]+step) % 3
                if any(neighbor):
                    row[sum(value != 0 for value in neighbor)-1] -= 1
        assert quotient.setdefault(shell, row) == row
    for x in range(5):
        rows = [[quotient[i+1][j] - 2*x*(i == j) for j in range(4)] for i in range(4)]
        assert determinant(rows) == 4*(4*x**4 - 44*x**3 + 147*x*x - 147*x + 6)
    def resolvent(x):
        return sum(comb(4,j)*2**j / (Fraction(3*j,2)-x) for j in range(5))
    assert resolvent(Fraction(1,24)) == Fraction(-20483928,38022985)
    assert resolvent(Fraction(1,23)) == Fraction(15252381,31988815)
    print("80 individual site rows, degree-four determinant and both rational endpoints passed")


if __name__ == "__main__":
    check()
