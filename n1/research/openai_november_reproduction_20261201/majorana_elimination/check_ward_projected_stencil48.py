"""Check the convexity and Ward numerator on the reflected eight-origin panel."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import lzma

from sympy import Matrix

from check_heavy_ward_reflection import readings
from check_rhmc_ward_first_batches import mean
from check_rhmc_ward_multiperiod import decimal_bounds
from check_ward_matched_large_clocks import include_period48_lifts, matched_fields, packet_pins
from check_winding_origins import add, determinant, difference


def projected_stencil(field):
    projected = {}
    full = {}
    for shift in (-1, 0, 1):
        clock = 16 + shift
        for spin, sink, source in product((-1, 1), 'EB', 'EB'):
            key = shift, spin, sink, source
            reversed_key = 48 - clock - 16, -spin, source, sink
            # readings uses only the real part of each ordered plane.
            projected[key] = mean([field[key], field[reversed_key]]), None
        for spin in (-1, 1):
            planes = [projected[shift, spin, x, y][0] for x, y in product('EB', repeat=2)]
            full[clock, spin] = tuple(sum(column) for column in zip(*planes, strict=True))
    def curvature(spin):
        return difference(add(full[15, spin], full[17, spin]),
                          add(full[16, spin], full[16, spin]))
    return readings(projected)[-1], (full[17, -1], curvature(1), curvature(-1))


def signed_weights(forms, numerators):
    # Coordinates are 10^7 times the three unscaled positive physical readings.
    center = Matrix(3, 3, lambda r, i: 10**7*sum(forms[i][r])/2)
    radius = Matrix(3, 3, lambda r, i: 10**7*(forms[i][r][1]-forms[i][r][0])/2)
    inverse = center.inv()
    variation = inverse.applyfunc(abs)*radius
    assert max(sum(variation.row(i)) for i in range(3)) < F(37,10000)
    error = (Matrix.eye(3)-variation).inv()*variation*inverse.applyfunc(abs)
    assert min(error) >= 0

    middle = Matrix(3, 3, lambda i, k: 10**18*sum(numerators[i,k])/2)
    spread = Matrix(3, 3, lambda i, k: 10**18*(numerators[i,k][1]-numerators[i,k][0])/2)
    magnitude = inverse.applyfunc(abs)
    total = magnitude + error
    # Enclose the changes of the two inverse factors and of the middle matrix.
    transformed = inverse.T*middle*inverse
    loss = (total.T*spread*total + error.T*middle.applyfunc(abs)*total
            + magnitude.T*middle.applyfunc(abs)*error)
    lower = min(transformed - loss)
    ones = Matrix.ones(1, 3)
    price = max((ones*inverse).applyfunc(abs) + ones*error)
    assert lower > 446 and price < F(638,1000)
    assert F(446)/F(638,1000)**2 > 1090
    return decimal_bounds((lower/price**2,lower/price**2), 1)


def replay():
    packed = Path(__file__).with_name('ward_matched_clocks48.json.xz').read_bytes()
    assert sha256(packed).hexdigest() == packet_pins[48]
    archive = json.loads(lzma.decompress(packed))
    expected = {
        -1: [(-163, -162), (359, 360), (323, 324)],
         1: [(-163, -162), (355, 356), (319, 320)],
    }
    lower = ((-2382, -43147, -24246),
             (-43147, 596824, 352875),
             (-24246, 352875, 214391))
    for sign in (-1, 1):
        fields, direct, *_ = matched_fields(48, archive, sign)
        include_period48_lifts(archive, sign, fields, direct)
        rows, forms = zip(*(projected_stencil(field) for field in fields), strict=True)
        curvature = [field[2] for field in forms]
        bounds = [decimal_bounds(v, 10**9) for v in curvature]
        assert bounds == expected[sign]
        assert curvature[0][1] < 0
        assert curvature[1][1] <= -F(9,4)*curvature[0][1]
        assert curvature[2][1] <= -2*curvature[0][1]
        numerators = {}
        for i, k in product(range(3), repeat=2):
            numerator = mean([determinant(rows[i][1], rows[k][2]),
                              determinant(rows[k][1], rows[i][2])])
            assert 10**18*numerator[0] > lower[i][k]
            numerators[i,k] = numerator
        print(sign, 'second differences in billionths', bounds,
              'signed-weight lower margin', signed_weights(forms, numerators))

    # Every coefficient involving parent 0 in the lower form is negative.
    prices = (F(9,4), F(2))
    reduced = [[lower[i][k] + lower[0][k]*prices[i-1] + lower[i][0]*prices[k-1]
                + lower[0][0]*prices[i-1]*prices[k-1] for k in (1,2)] for i in (1,2)]
    assert reduced == [[F(3124829,8), F(402617,2)], [F(402617,2), 107879]]
    margin = min(map(min, reduced))/(1+max(prices))**2
    assert margin == F(1726064,169) and margin > 10200
    print('lower bound for the scaled numerator under convexity', margin)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    replay()
