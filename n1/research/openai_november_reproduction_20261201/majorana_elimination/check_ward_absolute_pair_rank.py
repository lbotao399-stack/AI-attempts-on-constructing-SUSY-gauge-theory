"""Finite-rank envelopes and signed cancellations on archived Wilson Ward rows."""

from fractions import Fraction as F
from itertools import product
from math import ceil, floor, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_ward_weight_sign import expand_runs, mean_rows, measurements, scaled_matrix


def magnitude(interval):
    lo, hi = interval
    return (0 if lo <= 0 <= hi else min(abs(lo), abs(hi)), max(abs(lo), abs(hi)))


def enclose(kernel):
    # The signed sum divided by the sum of absolute entries is nondecreasing
    # in each entry. The class probabilities here are equal.
    def cancellation(side):
        values = [x[side] for row in kernel for x in row]
        return sum(values)/sum(map(abs, values))

    mag = [[magnitude(x) for x in row] for row in kernel]
    sums = [[sum(x[side] for x in row) for side in range(2)] for row in mag]
    assert all(lo > 0 for lo, _ in sums)
    assert all(kernel[i][j] == kernel[j][i] for i, j in product(range(len(mag)), repeat=2))
    bounds = []
    for side in range(2):
        result = F(0)
        for i, row in enumerate(mag):
            for j, entry in enumerate(row):
                x, other = entry[side], entry[1-side]
                # x²/[(x+a)(x+b)] increases in x and decreases in a,b.
                a, b = sums[i][1-side]-other, sums[j][1-side]-other
                if x:
                    result += x**2/((x+a)*(x+b))
        bounds.append(result)
    return (floor(10**6*cancellation(0)), ceil(10**6*cancellation(1)),
            floor(10**6*bounds[0]), ceil(10**6*bounds[1]))


def check_rows(rows, period, expected):
    num = scaled_matrix(rows, 0, 1)
    den = scaled_matrix(rows, 1, 1)
    contrasts = [num, den]
    for sign in (1, -1):
        kernel = [[tuple(x[h] + sign*y[h if sign == 1 else 1-h]/period for h in (0, 1))
                   for x, y in zip(px, dx)] for px, dx in zip(num, den)]
        contrasts.append(kernel)
    measured = [enclose(k) for k in contrasts]
    assert measured == expected, (period, measured)
    print(period, len(rows), measured)


def check_records():
    runs = list(expand_runs())
    expected = {
        (36, "seeds"): [(-815427,-815419,1012352,1012412),(-808579,-808570,1020058,1020112),
                        (-815145,-815137,1012017,1012076),(-815754,-815744,1012834,1012903)],
        (42, "seeds"): [(641904,641956,1286416,1286691),(790380,790404,1173191,1173399),
                        (654065,654117,1292001,1292275),(627916,627981,1278717,1279019)],
        (48, "checkpoints"): [(997404,997422,1186421,1187240),(967846,967884,1203018,1203640),
                              (996965,996995,1183889,1184698),(997565,997584,1188982,1189875)],
        (48, "seeds"): [(1000000,1000000,1155864,1156513),(987216,987230,1190221,1190726),
                        (1000000,1000000,1155257,1155898),(1000000,1000000,1157016,1157722)],
    }
    for period, checkpoints in ((36, 8), (42, 1), (48, 2)):
        histories = [measurements(r, period, checkpoints)[0] for r in runs if r["period"] == period]
        seeds = [mean_rows(one) for one in histories]
        check_rows(seeds, period, expected[period, "seeds"])
        if period == 48:
            check_rows([row for one in histories for row in one], period, expected[period,"checkpoints"])


def check_envelope():
    left = [(F(0),F(0)), (F(2),F(3)), (F(-2),F(1)), (F(1),F(-1))]
    right = [(F(-3),F(2)), (F(3),F(1)), (F(-2),F(-1))]
    mu, nu = [F(1, 4)]*4, [F(1, 3)]*3
    signed = sum(p*q*(x[0]*y[0]+x[1]*y[1]) for p, x in zip(mu,left) for q, y in zip(nu,right))
    total = sum(p*q*abs(x[0]*y[0]+x[1]*y[1]) for p, x in zip(mu,left) for q, y in zip(nu,right))
    for k in (1, 2, 5):
        nodes = list(product(range(-k,k+1), repeat=2))
        first = []
        for x in left:
            t = sum(map(abs, x))
            first.append([t*prod(max(F(0), 1-abs(k*x[i]/t-z[i])) for i in range(2))
                          if t else F(0) for z in nodes])
        second = [[F(z[0]*y[0]+z[1]*y[1], k) for y in right] for z in nodes]
        budget = sum(sum(p*a[l] for p,a in zip(mu,first)) *
                     sum(q*abs(b) for q,b in zip(nu,second[l])) for l in range(len(nodes)))
        loss = (sum(p*sum(map(abs,x)) for p,x in zip(mu,left)) *
                sum(q*sum(map(abs,y)) for q,y in zip(nu,right)))/k
        assert total <= budget <= total+loss
        accept = mean = second_moment = F(0)
        for i, x in enumerate(left):
            for j, y in enumerate(right):
                products = [first[i][l]*second[l][j] for l in range(len(nodes))]
                z, envelope = sum(products), sum(map(abs, products))
                assert z == x[0]*y[0]+x[1]*y[1] and abs(z) <= envelope
                if envelope:
                    prob = mu[i]*nu[j]*envelope/budget
                    accept += prob*abs(z)/envelope
                    mean += prob*budget*z/envelope
                    second_moment += prob*(budget*z/envelope)**2
        assert 0 < accept == total/budget <= 1
        assert mean == signed and second_moment <= budget*total
        if k == 1:
            assert accept < 1


def check_sharp_rank():
    matrices = [(1,0,0,1),(0,1,-1,0),(1,0,0,-1),(0,1,1,0)]

    def polarization(x,y):
        return F(x[0]*y[3]+y[0]*x[3]-x[1]*y[2]-y[1]*x[2], 2)

    kernel = [[polarization(x,y) for y in matrices] for x in matrices]
    assert [kernel[i][i] for i in range(4)] == [1,1,-1,-1]
    rows = [sum(map(abs,row)) for row in kernel]
    assert sum(x*x/(rows[i]*rows[j]) for i,row in enumerate(kernel) for j,x in enumerate(row)) == 4


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_sharp_rank()
    check_envelope()
    check_records()
