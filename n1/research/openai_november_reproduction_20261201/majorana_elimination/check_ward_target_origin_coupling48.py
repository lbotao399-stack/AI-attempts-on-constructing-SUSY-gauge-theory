"""Interval certificates for origin and field pairings of three period-48 histories."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product

from check_ward_target_trajectories48 import (
    center_rows, certified, compare_inputs, decimal_bounds, determinant, lift_defect, linear_form,
    mean, packet_pins, pinned, raw_rows, target_rows,
)


def origin_pairs(packet, sign, jobs):
    parents = pinned('ward_matched_clocks48.json.xz', packet_pins[48])
    fields = []
    suffix = 'minus' if sign < 0 else 'plus'
    for chain, job in jobs:
        name = f'b08-correct04-48-{chain}-{suffix}'
        start = raw_rows(parents['runs'][f'b08-queue04-48-{chain}-minus'])[0]
        target_rows(packet, chain, sign, start['input_sha256'], job)
        _, _, field, _, lift, *samples = raw_rows(packet['runs'][name])
        defect = lift_defect(lift['lift'], field['sha256'], 48, F(1,100000))
        fields.append([center_rows(certified(s['ward'], s['origin'], 48, sign), defect)
                       for s in samples])
    # offset 0 selects identical origins and offset 1 selects opposite origins.
    endpoints = []
    for offset in (0, 1):
        entries = {}
        for i, k in combinations_with_replacement(range(len(fields)), 2):
            entries[i,k] = tuple(mean([
                determinant(fields[a][u][r], fields[b][u ^ offset][r+1])
                for a,b in ((i,k),(k,i)) for u in (0,1)
            ]) for r in (1,0))
        endpoints.append(entries)
    return endpoints


def ordered_form(entries, left, right):
    weights = [(left[i]*right[k], entries[min(i,k),max(i,k)])
               for i,k in product(range(3), repeat=2)]
    return tuple(linear_form([(w,box[r]) for w,box in weights]) for r in (0,1))


def independent_floor(endpoints):
    contrasts = []
    for pair in endpoints[0]:
        num, den = [mean([entries[pair][r] for entries in endpoints]) for r in (0,1)]
        contrast = linear_form([(1,num),(-F(29,84),den)])
        assert contrast[0]*10**18 > 50153
        contrasts.append(decimal_bounds(contrast,10**18))
    return contrasts


def separates(rows, threshold):
    # Find u in [0,1] with u P + (1-u)(-delta) > threshold in every row.
    lower, upper = F(0), F(1)
    for p, negative_delta in rows:
        slope = p-negative_delta
        if slope > 0:
            lower = max(lower, (threshold-negative_delta)/slope)
        elif slope < 0:
            upper = min(upper, (threshold-negative_delta)/slope)
        elif negative_delta <= threshold:
            return False
    return lower < upper


def certify_triangle(endpoints, vertices, threshold, depth):
    # Bilinearity and nonnegative barycentric weights give the six controls.
    rows = []
    for entries in endpoints:
        for left, right in combinations_with_replacement(vertices, 2):
            p, den = ordered_form(entries, left, right)
            rows.append((p[0]*10**18, -den[1]*10**18))
    if separates(rows, threshold):
        return 1
    assert depth > 0, vertices
    a,b,c = vertices
    def midpoint(v, w):
        return tuple((i+j)/2 for i,j in zip(v,w,strict=True))
    ab,bc,ca = midpoint(a,b),midpoint(b,c),midpoint(c,a)
    parts = ((a,ab,ca),(ab,b,bc),(ca,bc,c),(ab,bc,ca))
    return sum(certify_triangle(endpoints, part, threshold, depth-1) for part in parts)


def replay():
    minus = pinned('ward_target_trajectories48.json.xz',
                   'f8b2752b6c1c78a6de0f1570422322f59e3a7f54c6769e95423f5b084388985f')
    ends = origin_pairs(minus,-1,[(0,6147758),(1,6147759),(3,6147760)])
    print('Independent origins, scaled contrast per unordered pair:', independent_floor(ends))
    simplex = tuple(tuple(F(i == j) for j in range(3)) for i in range(3))
    assert certify_triangle(ends,simplex,F(11937),16) == 28
    near = (F(2140,3871),F(0),F(1731,3871))
    p,d = ordered_form(ends[1],near,near)
    print('Opposite origins at the stated weights:', decimal_bounds(p,10**18), decimal_bounds(d,10**18))
    assert max(p[1], -d[0])*10**18 < 12019
    common = [linear_form([(F(13,18),ends[0][0,0][r]),(F(5,18),ends[0][2,2][r])])
              for r in (0,1)]
    assert [decimal_bounds(z,10**18) for z in common] == [(-4895,-4830),(19194,19301)]

    plus = pinned('ward_target_positive48.json.xz',
                  'd344cf084b3d29a99e961c5b3e4183b8195b06337effd4dcfa811c11e20d7eaa')
    third = pinned('ward_target_third_positive48.json.xz',
                   '64ec4629b2a8c40733105cd34b1f89b584e08f669366640106a182c0572381d6')
    assert plus['runs'].keys().isdisjoint(third['runs'])
    plus = {'runs':plus['runs'] | third['runs']}
    for i in (0,1,3):
        name = f'b08-correct04-48-{i}-'
        compare_inputs(minus['runs'][name+'minus'],plus['runs'][name+'plus'])
    positive_ends = origin_pairs(plus,1,[(0,6148444),(1,6148445),(3,6149071)])
    assert all(raw_rows(run)[2]['accepted'] == 4 for run in plus['runs'].values())
    target = [((-156,-90),(34164,34270)),((147,209),(34979,35080))]
    for sign, entries, bounds in zip((-1,1),(ends,positive_ends),target,strict=True):
        def same(weight):
            return tuple(linear_form([(weight,entries[0][0,0][r]),
                                      (1-weight,entries[0][2,2][r])]) for r in (0,1))
        assert tuple(decimal_bounds(z,10**18) for z in same(F(51,70))) == bounds
        for weight in (F(72837,100000), F(72869,100000)):
            p,d = same(weight)
            assert (p[1] < 0 if sign < 0 else p[0] > 0) and d[0] > 0
        uniform = (F(1,3),)*3
        iid = [mean([ordered_form(e,uniform,uniform)[r] for e in entries]) for r in (0,1)]
        print('Independent fields and origins; mass sign',sign,
              [decimal_bounds(z,10**18) for z in iid])
        expected_iid = {-1:[(-26222,-26163),(-852900,-852777)],
                        1:[(-25857,-25802),(-834598,-834482)]}
        assert [decimal_bounds(z,10**18) for z in iid] == expected_iid[sign]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    replay()
