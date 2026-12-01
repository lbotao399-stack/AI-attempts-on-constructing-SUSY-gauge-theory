"""One CAR mode on a six-site circle with two distinct interior seam layers."""
from fractions import Fraction
from itertools import permutations
from math import prod


def multiply_pair(polynomial, first, second, coefficient):
    mask = (1 << first) | (1 << second)
    result = dict(polynomial)
    for occupied, value in polynomial.items():
        if occupied & mask:
            continue
        sign = (-1)**(first > second)
        for slot in (first, second):
            sign *= (-1)**((occupied >> (slot+1)).bit_count())
        key = occupied | mask
        result[key] = result.get(key, 0) + sign*coefficient*value
    return result


def partition(layer_weights):
    count = len(layer_weights)
    size = 2*count
    hop = Fraction(1,2)
    # Exponent pairs use the interleaved top psi_0,bar_0,...,psi_5,bar_5.
    result = {0:1}
    matrix = [[0]*count for _ in range(count)]
    for site, weight in enumerate(layer_weights):
        neighbor = (site+1) % count
        result = multiply_pair(result, 2*site, 2*site+1, 1)
        result = multiply_pair(result, 2*neighbor, 2*site+1, -hop*weight)
        matrix[site][site] = 1
        matrix[site][neighbor] = -hop*weight
    determinant = 0
    for columns in permutations(range(count)):
        inversions = sum(i > j for k,i in enumerate(columns) for j in columns[k+1:])
        determinant += (-1)**inversions * prod(matrix[i][j] for i,j in enumerate(columns))
    assert determinant == result[(1 << size)-1]
    # Empty occupation has weight one; the odd occupation wraps the circle.
    assert determinant == 1 - hop**count*prod(layer_weights)
    return determinant


def check():
    periodic = partition([1]*6)
    first = [1,-1,1,1,1,1]
    reflected = [1,1,1,-1,1,1]
    double = [a*b for a,b in zip(first,reflected)]
    other = partition(first)
    assert periodic == partition(double) == Fraction(63,64)
    assert other == partition(reflected) == Fraction(65,64)
    ratio = other/periodic
    assert 1-ratio == -Fraction(2,63)
    assert 2-2*ratio == -Fraction(4,63)
    print("Exterior polynomial, determinant and CAR trace agree; negative square = -4/63")


if __name__ == "__main__":
    check()
