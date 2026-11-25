"""Exact path-average and curl norms for repeated side-three blocking."""
from collections import Counter
from fractions import Fraction


def convolve(left, right):
    result = Counter()
    for x, left_count in left.items():
        for y, right_count in right.items():
            result[x + y] += left_count * right_count
    return result


def interval(side):
    return Counter({x: 1 for x in range(side)})


def square_norm(counts):
    return sum(count * count for count in counts.values())


def main():
    tangential = interval(1)
    transverse = interval(1)
    innovation = Fraction(0)
    for depth in range(6):
        side = 3**depth
        assert transverse == interval(side)
        assert tangential == convolve(interval(side), interval(side))
        differences = [tangential[x] - tangential[x-1] for x in range(2 * side)]
        derivative_norm = sum(value * value for value in differences)
        curl_norm = Fraction(2 * derivative_norm * square_norm(tangential)
                             * square_norm(transverse)**2, side**8)
        assert curl_norm == Fraction(4 * (2 * side**2 + 1), 3 * side**4)
        innovation += curl_norm
        assert innovation == (3 * (1 - Fraction(1, 9)**(depth+1))
                              + Fraction(27, 20) * (1 - Fraction(1, 81)**(depth+1)))
        stride_offsets = Counter({side * digit: 1 for digit in range(3)})
        tangential = convolve(tangential, convolve(stride_offsets, stride_offsets))
        transverse = convolve(transverse, stride_offsets)
    print("Side-three offset composition and plaquette curl variance verified through side 243.")


if __name__ == "__main__":
    main()
