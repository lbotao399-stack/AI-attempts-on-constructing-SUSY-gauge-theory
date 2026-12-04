"""Certify the empirical Ward denominator on the entire four-origin simplex."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations_with_replacement, permutations
import json
import lzma
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from check_heavy_ward_reflection import readings
from check_rhmc_ward_continued_fields import certified
from check_rhmc_ward_first_batches import mean
from check_rhmc_ward_matched_endpoints import interval_ratio
from check_ward_rotating_endpoints import outward
from check_ward_thermal_planes import certified_planes, load, read_receipt
from check_winding_origins import determinant, difference

origins = (0, 9, 18, 27)


def measurements():
    archive = (here / 'ward_origin_poles36.json.xz').read_bytes()
    assert sha256(archive).hexdigest() == '79ea1982583279bbf3c5dd928052ecaf80298e77f2a033075fd3a35f58ab26ef'
    data = json.loads(lzma.decompress(archive))
    assert len(data['runs']) == 24 and len(data['sources']) == 6
    for source in data['sources'].values():
        assert sha256(source['source'].encode()).hexdigest() == source['sha']
    parents = load('rhmc_ward_continued_fields.json.xz')['starts']
    rows = {}
    digests = set()
    for sign in (-1, 0, 1):
        accepted = 0
        for chain in range(8):
            name = (f'b08-zero04-0-{chain}' if sign == 0 else
                    f'b08-pair04-0-{chain}-' + ('minus' if sign < 0 else 'plus'))
            header, field, *records = data['runs'][name]
            parent, *_ = read_receipt(parents[f'b08-abs02-36-{chain}'])
            assert header == dict(batches=1, input_sha256=parent['sha256'], period=36,
                                  seed=4103600+chain, sign=sign, steps=14)
            assert field['steps'] == 14 and field['seed'] == header['seed']
            assert field['configuration'].endswith(f'm{-sign/2592:.6f}n14') or (
                sign == 0 and field['configuration'].endswith('m-0.000000n14'))
            assert 0 <= field['accepted'] <= 14
            accepted += field['accepted']
            digests.add(field['sha256'])
            for origin, record in zip((*origins, 1, 10, 19, 28), records, strict=True):
                assert record['field_sha256'] == field['sha256'] and record['origin'] == origin
                assert all(re.fullmatch(r'[0-9a-f]{64}', record[key])
                           for key in ('field_sha256', 'raw_line_sha', 'ward_sha'))
                raw = record['ward']
                direct = certified(raw, origin, 36, sign)
                planes = certified_planes(raw, F(sign, 2592), (-1, 0, 1))
                split = readings(planes)[-1]
                values = []
                for left, right in zip(direct, split, strict=True):
                    row = [(max(a, c), min(b, d)) for (a, b), (c, d) in zip(left, right, strict=True)]
                    assert all(a <= b for a, b in row)
                    values.append(row)
                rows[sign, chain, origin] = values
        assert accepted == 110
    assert len(digests) == 24
    return rows


def coefficients(rows, sign, column, clocks=origins):
    # Columns (C,T) give the denominator, (T,S) the numerator.
    def ordered(h, k):
        return mean([determinant(rows[sign, i, h][column], rows[sign, j, k][column+1])
                     for i, j in permutations(range(8), 2)])
    return {(h, k): mean((ordered(h, k), ordered(k, h)))
            for h, k in combinations_with_replacement(clocks, 2)}


def quadratic(parts, w):
    return tuple((1-w)**2*a + 2*w*(1-w)*b + w**2*c for a, b, c in zip(*parts, strict=True))


def root_interval(parts):
    result = []
    scale = 10**6
    for side in (0, 1):
        low, high = 0, scale
        while high - low > 1:
            mid = (low + high) // 2
            if quadratic(parts, F(mid, scale))[side] > 0:
                low = mid
            else:
                high = mid
        result.append((low, high)[side])
    return result


def translated_zero(rows, sign):
    clocks = (1, 10, 28)
    den, num = ([tuple(10**12*z for z in value) for value in
                 coefficients(rows, sign, col, clocks).values()] for col in (0, 1))
    def normalized(row):
        assert row[0][0] > 0
        return [(F(1), F(1)), *(interval_ratio(box, row[0]) for box in row[1:])]
    contrast = [difference(a, b) for a, b in zip(normalized(den), normalized(num), strict=True)]
    assert contrast[0] == (0, 0)
    assert contrast[1][0] > 0 and contrast[3][0] > 0
    assert max(contrast[i][1] for i in (2, 4, 5)) < 0
    assert num[0][0] > 10 and all(0 < a <= b < F(5, 2) for a,b in num[1:3])
    assert all(-12 < a <= b < -6 for a,b in num[3:])

    def value(poly, x, y, side):
        weights = (1, 2*x, 2*y, x*x, 2*x*y, y*y)
        return sum(v[side]*w for v,w in zip(poly, weights, strict=True))
    def y_at(x, side):
        lo, hi = F(0), F(1)
        assert value(contrast, x, lo, side) > 0 > value(contrast, x, hi, side)
        for _ in range(42):
            y = (lo+hi)/2
            if value(contrast, x, y, side) > 0:
                lo = y
            else:
                hi = y
        return (lo, hi)[side]
    boxes = {-1:(990491,990645), 0:(990828,990978), 1:(991162,991309)}
    xlo, xhi = [F(i, 10**6) for i in boxes[sign]]
    assert value(num, xlo, y_at(xlo, 1), 0) > 0
    assert value(num, xhi, y_at(xhi, 0), 1) < 0
    ylo, yhi = y_at(xlo, 0), y_at(xhi, 1)
    w10 = xlo/(1+xlo+yhi), xhi/(1+xhi+ylo)
    w28 = ylo/(1+xhi+ylo), yhi/(1+xlo+yhi)
    result = outward(w10, 10**6), outward(w28, 10**6)
    assert result == {-1:((462116,462177),(71281,71332)),
                      0:((462144,462204),(71385,71434)),
                      1:((462171,462230),(71488,71536))}[sign]
    return result


def verify():
    rows = measurements()
    shapes = []
    masses = []
    for sign in (-1, 0, 1):
        den = coefficients(rows, sign, 0)
        num = coefficients(rows, sign, 1)
        print(sign, 'translated common zero, weights at 10 and 28 / 10^6', translated_zero(rows, sign))
        a = den[0, 0]
        assert a[0] > 0 and max(v[1] for k, v in den.items() if k != (0, 0)) < 0
        assert max(v[1] for v in num.values()) < -F(2286505, 10**18)
        assert all(den[27, 27][1] < v[0] for k, v in den.items() if k != (27, 27))
        shapes.append({k: (-v[1]/a[1], -v[0]/a[0]) for k, v in den.items() if k != (0, 0)})
        cross = [den[0, k] for k in origins[1:]]
        face = [v for (h, k), v in den.items() if h > 0]
        hull = lambda boxes: (min(x for x, y in boxes), max(y for x, y in boxes))
        parts = (a, hull(cross), hull(face))
        assert quadratic(parts, F(1, 25))[0] > 0 and quadratic(parts, F(2, 5))[1] < 0
        vertices = [root_interval((a, den[0, k], den[k, k])) for k in origins[1:]]
        radius = outward([x/2 for x in difference(a, den[27, 27])], 10**18)
        masses.append([outward(interval_ratio(quadratic((num[0, 0], num[0, 9], num[9, 9]), w),
                                              quadratic((a, den[0, 9], den[9, 9]), w)), 100)
                       for w in (F(11, 32), F(7, 20))])
        print(sign, 'vertex pole weights / 10^6', vertices, 'translation radius / 10^18', radius)
    factor = F(10131, 10000)
    for first, second in zip(shapes, shapes[1:]):
        assert all(second[key][0] > factor * v[1] for key, v in first.items())
        cross_upper = max(v[1] for (h, k), v in first.items() if h == 0)
        face_upper = max(v[1] for (h, k), v in first.items() if h > 0)
        q = F(2, 43)
        assert face_upper < 15 and 2*q*cross_upper + q*q*face_upper < 1
    w = F(2, 45)
    minimum = w*(1-w)**3/((1-w)**2+15*w**2)
    assert minimum < F(9, 200)
    assert (1-1/factor)*minimum == F(20830834, 39163659975) > F(1, 1900)
    assert masses == [[(-8388,-8287), (-21807,-21142)], [(-29653,-28479), (25025,25928)],
                      [(19615,20153), (8001,8091)]]
    print('Ward ratios / 100 at weights 11/32 and 7/20', masses)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    verify()
