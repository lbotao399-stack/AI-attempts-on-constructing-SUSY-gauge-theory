"""Check signed two-field mixtures against the reciprocity of the ordered Ward currents."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from math import ceil, floor

from check_rhmc_ward_first_batches import mean
from check_ward_complete_origins import field_orbits
from check_ward_thermal_planes import load, read_planes, read_receipt
from check_winding_origins import difference


def complete_planes(period):
    if period == 42:
        direct = field_orbits(42, [(0, 411505, Fraction(303, 10**28)),
                                   (3, 412273, Fraction(34, 10**32))], 8, 6, 'therm')
        shards, cores, receipts = 7, 8, 18
    elif period == 48:
        direct = field_orbits(48, [(0, 213041, Fraction(574, 10**32)),
                                   (1, 213297, Fraction(13, 10**33))], 6, 10, 'recover')
        shards, cores, receipts = 24, 16, 48
    else:
        raise ValueError(period)
    archive = load(f'ward_ordered_planes{period}.json.xz')
    jobs = set()
    fields = []
    for chain, (digest, defect, by_time) in direct.items():
        samples = []
        for shard in range(shards):
            record = archive[f'b08-planes{period}03-{period}-{chain}-{shard}']
            assert record['job'] not in jobs
            jobs.add(record['job'])
            if record['exit'] == '0':
                assert record['account'].startswith(f'COMPLETED|{cores}|')
                rows = read_receipt(record)
            else:
                assert period == 42 and record['exit'] == '124' and record['account'].startswith('FAILED|8|')
                assert sha256(record['raw'].encode()).hexdigest() == record['sha']
                rows = [json.loads(line) for line in record['raw'].splitlines()]
                retry = archive[f'b08-retryplanes03-42-{chain}-{shard}']
                assert retry['exit'] == '0' and retry['account'].startswith('COMPLETED|16|')
                assert retry['job'] not in jobs
                jobs.add(retry['job'])
                rows.extend(read_receipt(retry))
            assert [r['origin'] for r in rows] == list(range(shard, period, shards))
            for r in rows:
                assert r['field_sha256'] == digest
                samples.append(read_planes(r['ward'], r['origin'], by_time[r['origin']], period=period))
        assert len(samples) == len(by_time) == period
        fields.append((samples, defect))
    assert len(jobs) == len(archive) == receipts
    return fields


def ordered_rows(period):
    return [ordered_skews(samples, defect) for samples, defect in complete_planes(period)]


def ordered_skews(samples, defect):
    # Each ordered plane entry has two columns and endpoint norms <= 6.
    lift = 2 * 2 * 36 * 105 * defect
    skews = []
    for lag, spin in product((-1, 0, 1), (1, -1)):
        lo, hi = mean([difference(s[lag, spin, 'E', 'B'], s[lag, spin, 'B', 'E'])
                       for s in samples])
        skews.append((lo-2*lift, hi+2*lift))
    return skews


def magnitude(box):
    lo, hi = box
    return max(lo, -hi, 0), max(abs(lo), abs(hi))


def distance(fields, root_range):
    first, second = fields
    slopes = [magnitude(difference(b, a)) for a, b in zip(first, second, strict=True)]
    assert all(s[0] > 0 for s in slopes)
    lower, upper = [], []
    for i, j in combinations(range(len(first)), 2):
        # Each slope has fixed sign, so the signed quotient is linear-fractional
        # in each coordinate separately. Its extrema occur at box vertices.
        ratios = [(a*d-b*c) / (2*(abs(b-a)+abs(d-c)))
                  for a,b,c,d in product(first[i], second[i], first[j], second[j])]
        lo, hi = magnitude((min(ratios), max(ratios)))
        lower.append(lo)
        upper.append(hi)
    at_root = []
    assert 0 <= root_range[0] <= root_range[1] <= 1
    for a, b in zip(first, second, strict=True):
        # Each endpoint is affine on the positive-weight interval.
        boxes = [tuple((1-h)*x+h*y for x,y in zip(a,b,strict=True)) for h in root_range]
        at_root.append(magnitude((min(v[0] for v in boxes), max(v[1] for v in boxes))))
    return (floor(10**12*max(lower)), ceil(10**12*max(upper)),
            floor(10**12*max(v[0] for v in at_root)/2),
            ceil(10**12*max(v[1] for v in at_root)/2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    result = distance(ordered_rows(42), (Fraction(18785, 100000), Fraction(18791, 100000)))
    assert result == (14143, 14160, 34531, 34560)
    print('Period 42 reciprocity distance x 10^12, all signed weights and root interval:', *result)
    result = distance(ordered_rows(48), (Fraction(22408, 100000), Fraction(22415, 100000)))
    assert result == (8662, 8682, 21522, 21543)
    print('Period 48 reciprocity distance x 10^12, all signed weights and root interval:', *result)
