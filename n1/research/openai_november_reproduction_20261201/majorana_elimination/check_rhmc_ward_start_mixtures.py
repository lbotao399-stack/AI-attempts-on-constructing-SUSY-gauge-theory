"""Replay all 18 lower-endpoint chains and vary their hot/cold mixing probability."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
import lzma
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from check_rhmc_ward_multiperiod import cross, decimal_bounds, measurements
from check_rhmc_ward_first_batches import determinant, mean, mean_rows, read_rows


def paired(left, right):
    return tuple(mean([determinant(left[i], right[j]), determinant(right[i], left[j])])
                 for i, j in ((1,2), (0,1)))


def integer_bounds(pair):
    return [decimal_bounds(col, 10**18) for col in pair]


def expand_runs():
    old = json.loads(lzma.decompress((here/'rhmc_ward_multiperiod.json.xz').read_bytes()))
    assert old['mass'] == '-1/2592'
    prefixes = {(r['period'], r['chain']): r for r in old['runs']}
    additions = json.loads(lzma.decompress((here/'rhmc_ward_start_mixtures.json.xz').read_bytes()))
    assert len(additions) == len({r['job'] for r in additions}) == 18
    assert len({(r['period'],r['chain']) for r in additions}) == 18
    for r in additions:
        prior = prefixes.get((r['period'], r['chain']))
        prefix = prior['raw'] if prior else ''
        assert sha256(prefix.encode()).hexdigest() == r['prefix']
        if prior:
            assert prior['job'] == r['job']
        else:
            assert r['period'] == 42 and r['job'] == {1:6076255, 4:6076257, 5:6076256}[r['chain']]
        yield dict(r, raw=prefix+r['suffix'])


def check():
    field_count = 0
    all_runs = list(expand_runs())
    for period, batches, seeds in ((36,8,8), (42,1,6), (48,2,4)):
        runs = [r for r in all_runs if r['period'] == period]
        assert [r['chain'] for r in runs] == list(range(seeds))
        rows = [measurements(r, period, batches) for r in runs]
        for r in runs:
            for line in r['raw'].splitlines():
                record = json.loads(line)
                if 'origin' in record:
                    vals = read_rows(record, period, Fraction(1,100))
                    assert all(abs(v) < 1 for row in vals for spin in row for v in spin)
        digests = {d for _,ds,_ in rows for d in ds}
        assert len(digests) == seeds*batches
        field_count += len(digests)
        fields = [mean_rows(f) for f,_,_ in rows]
        values = cross(fields)
        aggregate = integer_bounds([mean(column) for column in zip(*values)])
        positive = sum(v[0][0] > 0 for v in values)
        negative = sum(v[0][1] < 0 for v in values)
        assert positive + negative == len(values)
        print(period, 'accepted', sum(y for _,_,y in rows), '+/-', (positive,negative), aggregate)
        groups = [mean_rows(fields[i::2]) for i in range(2)]
        coefficients = []
        for a, b in ((0,0), (0,1), (1,1)):
            distinct = [v for (i,j),v in zip(combinations(range(seeds),2),values)
                        if tuple(sorted((i%2,j%2))) == (a,b)]
            averages = [mean(column) for column in zip(*distinct)]
            with_replacement = paired(groups[a], groups[b])
            coefficients.append(with_replacement)
            print((a,b), 'distinct', integer_bounds(averages), 'replacement', integer_bounds(with_replacement))
            for numerator in (averages[0], with_replacement[0]):
                assert numerator[1] < 0 if period == 36 else numerator[0] > 0
            if period != 36:
                assert with_replacement[1][0] > 1/Fraction(10**18)
        if period == 36:
            for batch in range(batches):
                pairs = cross([f[batch] for f,_,_ in rows])
                assert all(mean(col)[1] < 0 for col in zip(*pairs))
            for hot, expected in ((Fraction(11,400),1), (Fraction(69,2500),-1)):
                weights = ((1-hot)**2, 2*hot*(1-hot), hot**2)
                interval = tuple(sum(w*c[1][side] for w,c in zip(weights,coefficients)) for side in range(2))
                assert interval[0] > Fraction(1,10**18) if expected > 0 else interval[1] < -Fraction(1,10**18)
            assert coefficients[0][1][0] > 0 and coefficients[2][1][1] < 0
    assert field_count == 78
    eta = Fraction(1,2**90)
    floor = Fraction(1,105)
    bound = 4*eta*(576/(floor-8*eta)+1152/(floor*(floor-8*eta))+576/floor)
    assert bound < Fraction(1,2**64)
    assert 4*bound+2*bound**2 < Fraction(1,10**18)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    check()
