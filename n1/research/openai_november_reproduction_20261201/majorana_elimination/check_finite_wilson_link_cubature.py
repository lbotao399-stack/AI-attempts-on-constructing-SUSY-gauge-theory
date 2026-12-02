"""Check angular moments and native one-gluino minor signs with rational arithmetic."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def odd_product(k):
    return prod(range(1, k + 1, 2))


def sphere_moment(exponents):
    if any(n % 2 for n in exponents):
        return F(0)
    dimension = len(exponents)
    degree = sum(exponents)
    return F(prod(odd_product(n - 1) for n in exponents),
             prod(range(dimension, dimension + degree, 2)))


def golden_product(left, right):
    """Coefficients in the basis 1, tau with tau squared equal to 1 + tau."""
    a, b = left
    c, d = right
    return a*c + b*d, a*d + b*c + b*d


def golden_power(base, exponent):
    value = (1, 0)
    for _ in range(exponent):
        value = golden_product(value, base)
    return value


def check_axes():
    for exponents in product(range(6), repeat=3):
        degree = sum(exponents)
        if degree > 5:
            continue
        # The signs are independent on both nonzero coordinates of each orbit.
        numerator = [0, 0]
        for zero in range(3):
            for first, second in product((-1, 1), repeat=2):
                if exponents[zero]:
                    continue
                i, j = (zero+1) % 3, (zero+2) % 3
                factor = first**exponents[i] * second**exponents[j]
                pair = golden_power((0, 1), exponents[j])
                for h in range(2):
                    numerator[h] += factor * pair[h]
        expected = sphere_moment(exponents)
        if degree % 2:
            assert numerator == [0, 0]
        else:
            norm = golden_power((2, 1), degree//2)
            assert numerator == [12 * expected * value for value in norm]


def determinant(matrix):
    if not matrix:
        return F(1)
    return sum((-1)**j * a * determinant([row[:j] + row[j+1:] for row in matrix[1:]])
               for j, a in enumerate(matrix[0]) if a)


def reduced_minor(rotation, rows, columns):
    if len(rows) != len(columns):
        return 0
    if len(rows) in (0, 3):
        return 1
    if len(rows) == 1:
        return rotation[rows[0]][columns[0]]
    i, = set(range(3)) - set(rows)
    j, = set(range(3)) - set(columns)
    return (-1)**(i+j) * rotation[i][j]


def check_minor_sectors():
    # Quaternion (1,2,2,4)/5, with two identical spin copies.
    rotation = [[F(v, 25) for v in row] for row in ((-15, 0, 20), (16, -15, 12), (12, 20, 9))]
    assert determinant(rotation) == 1
    count = 0
    for degree in range(7):
        for rows, cols in product(combinations(range(6), degree), repeat=2):
            actual = determinant([[rotation[i % 3][j % 3] if i//3 == j//3 else 0
                                   for j in cols] for i in rows])
            expected = prod(reduced_minor(rotation, [i % 3 for i in rows if i//3 == copy],
                                          [j % 3 for j in cols if j//3 == copy])
                            for copy in range(2))
            assert actual == expected
            count += 1
    assert count == 924
    return count


def check_haar_rules():
    # The 13 rotations act on SO(3) and the 26 lifted nodes act on SU(2).
    m1, m2 = F(-1, 2), F(1, 2)
    offset = (1-2*m1+m2)/(1-m1)
    w = (1-m1)/offset
    assert 1-offset == F(-2, 3) and 1-w == F(1, 10)
    assert 1-w+w*(1-offset) == m1 and 1-w+w*(1-offset)**2 == m2

    checked = 0
    for exponents in product(range(6), repeat=4):
        if sum(exponents) > 5:
            continue
        real, *imag = exponents
        imaginary_degree = sum(imag)
        value = F(0)
        if real % 2 == 0 and imaginary_degree % 2 == 0:
            for x_squared, pair_weight in ((F(1), F(1, 10)), (F(1, 6), F(9, 10))):
                value += (pair_weight * x_squared**(real//2) *
                          (1-x_squared)**(imaginary_degree//2) * sphere_moment(imag))
        assert value == sphere_moment(exponents)
        checked += 1
    assert checked == comb(9, 4)
    return checked


def exponential_bounds(t, degree):
    term = F(1)
    total = term
    for k in range(1, degree + 1):
        term *= t / k
        total += term
    tail = term*t/(degree+1) / (1-t/(degree+2))
    return total, total+tail


def check_tilted_flat_staple():
    # s = 24 log(36). Compare the radial nodes at two rational tilts.
    tilts = (F(86), F(8601,100))
    assert exponential_bounds(tilts[0]/24, 48)[1] < 36
    assert exponential_bounds(tilts[1]/24, 48)[0] > 36
    intervals = [(9184,9186), (9675,9677), (9922,9924)]
    for tilt in tilts:
        # Haar real-coordinate moments are Catalan(k)/4^k at even order 2k.
        truncation = 384
        moments = [F(0)]*6
        term = F(1)
        for k in range(truncation+1):
            for j in range(6):
                h = j+k
                if h % 2 == 0:
                    moments[j] += term * F(comb(h,h//2), (1+h//2)*2**h)
            term *= tilt/(k+1)
        tail = term / (1-tilt/(truncation+2))
        scale = 10**38
        assert tail/moments[0] < F(1,scale)
        # Divide all true moments by the same positive truncated vacuum moment.
        reduced = [F(int(m/moments[0]*scale), scale) for m in moments]
        assert all(0 <= m <= 1 for m in reduced)
        for (left,right), (left_sign,right_sign) in zip(intervals, ((-1,1),(1,-1),(-1,1))):
            for endpoint, sign in ((left,left_sign),(right,right_sign)):
                x = F(endpoint,10000)
                matrix = [[x*reduced[i+j]-reduced[i+j+1] for j in range(3)] for i in range(3)]
                # Moment error <2/scale, entry error <4/scale, both entry bounds <3.
                # Telescope each of the six triple products in the determinant.
                assert sign*determinant(matrix) > F(6*3*3**2*4,scale)
    return intervals


def check_gamma_support():
    moments = [F(1)]
    for j in range(5):
        moments.append(moments[-1]*(j+F(3,2)))
    cubic = (F(-105,8),F(105,4),F(-21,2),F(1))
    for j in range(3):
        assert sum(c*moments[i+j] for i,c in enumerate(cubic)) == 0
    x = F(57,8)
    assert sum(c*x**i for i,c in enumerate(cubic)) > 0
    assert 3*x*x-21*x+F(105,4) > 0 and 6*x-21 > 0


if __name__ == '__main__':
    check_axes()
    print('Icosahedron integrates every sphere monomial through degree five.')
    print('Ordered minors of the two-spin adjoint bond:', check_minor_sectors())
    print('Haar quaternion moments on the lifted 26-node rule:', check_haar_rules())
    check_gamma_support()
    print('Flat N=36 radial nodes in 1/10000 units:', check_tilted_flat_staple())
