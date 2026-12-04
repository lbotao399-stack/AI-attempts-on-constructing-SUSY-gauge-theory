"""Enclose the distance of the three-field affine plane to six Ward reciprocity identities."""
from fractions import Fraction
from itertools import product
from math import ceil, floor

from check_ward_ordered_orbits import magnitude, ordered_rows, ordered_skews
from check_ward_thermal_planes import certified, load, read_planes, read_receipt
from check_winding_origins import add, difference, times
from hashlib import sha256
import json


def third_complete_planes(archive):
    start, *quarter = read_receipt(load('rhmc_ward_continued_fields.json.xz')['starts']['b08-abs02-48-3'])
    digest = start['sha256']
    assert [row['origin'] for row in quarter] == [0,12,24,36]
    assert all(row['sha256'] == digest for row in quarter)
    refs = {row['origin']: certified(row['ward'],row['origin'],48,-1) for row in quarter}
    price_job = archive['price']
    assert price_job['exit'] == '0' and price_job['account'].startswith('COMPLETED|1|')
    scan, = read_receipt(price_job)
    assert scan['field_sha256'] == digest and scan['period'] == 48
    assert scan['units'] == 65536 and scan['half_trace_error_per_face'] == '1/250'
    assert len(scan['redistributed_floors']) == 16 and max(scan['redistributed_floors']) == 35973
    price = Fraction(35973,65536) - Fraction(1,250)
    q = Fraction(1,240000)
    assert (80/q)**1250 < 48**int(10000*price)
    tail = Fraction(6*48**4,80)*q**6/(1-q)
    jobs, origins = {archive['price']['job']}, {}
    missing = []
    for shard in range(24):
        rec = archive[f'b08-third4803-48-3-{shard}']
        assert rec['job'] not in jobs and rec['account'].split('|')[1] == '12'
        jobs.add(rec['job'])
        expected = [shard,shard+24]
        if rec['exit'] == '0':
            assert rec['account'].startswith('COMPLETED|12|')
            rows = read_receipt(rec)
            assert len(rows) == 2
        else:
            assert rec['exit'] == '124' and rec['account'].startswith('FAILED|12|')
            assert sha256(rec['raw'].encode()).hexdigest() == rec['sha']
            rows = [json.loads(line) for line in rec['raw'].splitlines()]
            assert len(rows) < 2
            missing.extend(expected[len(rows):])
        for origin,row in zip(expected[:len(rows)],rows,strict=True):
            assert row['field_sha256'] == digest and row['origin'] == origin and origin not in origins
            origins[origin] = read_planes(row['ward'],origin,refs.get(origin),period=48)
    assert len(missing) == 31
    for i in range(4):
        rec = archive[f'b08-thirdgroup03-48-3-{i}']
        assert rec['job'] not in jobs and rec['exit']=='0' and rec['account'].startswith('COMPLETED|45|')
        jobs.add(rec['job'])
        rows = read_receipt(rec)
        assert sorted(r['origin'] for r in rows) == sorted(missing[i::4])
        for row in rows:
            origin = row['origin']
            assert row['field_sha256'] == digest and origin not in origins
            origins[origin] = read_planes(row['ward'],origin,refs.get(origin),period=48)
    assert set(origins) == set(range(48)) and len(jobs) == len(archive)
    return list(origins.values()), tail/(1-tail)


def third_field(archive):
    return ordered_skews(*third_complete_planes(archive))


def determinant(rows):
    x,y,z = rows
    return sum(x[i]*(y[j]*z[k]-y[k]*z[j]) for i,j,k in ((0,1,2),(1,2,0),(2,0,1)))


def fit(fields):
    # One unit here is 10^-18 in a single ordered entry. Half the skew is
    # the cost of making the two ordered entries equal in maximum norm.
    unit = 10**18
    halves = [[(floor(lo*unit/2), ceil(hi*unit/2)) for lo,hi in field] for field in fields]
    active = ((0,-1),(1,1),(4,1))
    boxes = [tuple(sorted(sign*v for v in field[channel]))
             for field in halves for channel,sign in active]
    costs, primal, dual = [], [[],[],[]], [[],[],[]]
    sign_of_denominator = set()
    ones = (1,1,1)
    for corner in product(*boxes):
        rows = [corner[i:i+3] for i in (0,3,6)]
        columns = list(zip(*rows,strict=True))
        weights = [determinant(rows[:i]+[ones]+rows[i+1:]) for i in range(3)]
        prices = [determinant(columns[:i]+[ones]+columns[i+1:]) for i in range(3)]
        denominator = sum(weights)
        assert denominator and denominator == sum(prices)
        sign_of_denominator.add(denominator > 0)
        costs.append(Fraction(determinant(rows), denominator))
        for i in range(3):
            primal[i].append(Fraction(weights[i], denominator))
            dual[i].append(Fraction(prices[i], denominator))
    assert len(sign_of_denominator) == 1
    assert min(costs) > 0 and all(min(v)>0 for v in primal+dual)
    bounds = [(min(v),max(v)) for v in primal]
    for j in (2,3,5):
        trial = (0,0)
        for w,field in zip(bounds,halves,strict=True):
            trial = add(trial,times(w,field[j]))
        assert magnitude(trial)[1] < min(costs)
    return ((floor(min(costs)/10**6),ceil(max(costs)/10**6)),
            [(floor(lo*10**8),ceil(hi*10**8)) for lo,hi in bounds])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    fields = ordered_rows(48)
    fields.append(third_field(load('ward_ordered_third48.json.xz')))
    error, weights = fit(fields)
    assert error == (6275,6293)
    assert weights == [(20518888,20741020),(41658983,41790848),(37599698,37690563)]
    print('144 field-origin records, 512 rational corners')
    print('Minimum entry correction in trillionths:', error)
    print('Unique minimizing weights in units of 10^-8:', weights)
