"""Aggregate exact row intervals from the first checkpoint of each 36^4 chain."""
from fractions import Fraction
from hashlib import sha256
import json
from itertools import combinations
import lzma
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from check_winding_origins import determinant


def mean(intervals):
    return tuple(sum(edge)/len(intervals) for edge in zip(*intervals, strict=True))


def mean_rows(fields):
    return [[mean([field[channel][spin] for field in fields]) for spin in range(2)]
            for channel in range(3)]


def read_rows(record, period=36, floor_threshold=Fraction(1, 78)):
    channels = []
    floors = []
    for line in record['ward'].splitlines():
        tag, *data = line.split()
        if tag == 'converted':
            assert int(data[0]) == period and int(data[1]) == record['origin']
        elif tag == 'spatial_floor':
            floors.append(Fraction(float.fromhex(data[0])))
        elif tag == 'cert_row':
            assert int(data[0]) == len(channels)
            a, b, c, d = (Fraction(float.fromhex(x)) for x in data[1:])
            assert a <= b and c <= d
            channels.append([(a, b), (c, d)])
    assert len(channels) == 3 and len(floors) == 1 and floors[0] > floor_threshold
    return channels


def check_bounds(interval, scale, lower, upper):
    assert lower < scale*interval[0] <= scale*interval[1] < upper


def main():
    data = json.loads(lzma.decompress((here/'rhmc_ward_first_batches.json.xz').read_bytes()))
    assert data['period'] == 36 and data['mass'] == '-1/2592'
    runs = data['runs']
    assert [entry['chain'] for entry in runs] == list(range(8))
    assert len({entry['job'] for entry in runs}) == 8
    means, configurations = [], set()
    accepted = 0
    for run in runs:
        assert sha256(run['raw'].encode()).hexdigest() == run['sha256']
        init, checkpoint, *rows = [json.loads(line) for line in run['raw'].splitlines()]
        assert init['period'] == 36 and init['hot'] == run['chain'] % 2
        assert init['seed'] == 200753 + 256*(36 + run['chain'])
        assert init['sweeps'] == (96 if init['hot'] else 48)
        assert checkpoint['batch'] == 0 and checkpoint['configuration'].endswith('n4')
        configurations.add(checkpoint['sha256'])
        assert all((r['sha256'], r['batch']) == (checkpoint['sha256'], 0) for r in rows)
        assert [r['origin'] for r in rows] == [0, 9, 18, 27]
        log = checkpoint['diagnostics']
        yes = sum('Configuration accepted.' in line for line in log)
        no = sum('Configuration rejected.' in line for line in log)
        assert yes + no == 4
        accepted += yes
        means.append(mean_rows([read_rows(r) for r in rows]))
    assert len(configurations) == 8 and accepted == 31
    cross = []
    for x, y in combinations(means, 2):
        numerator = mean([determinant(x[1], y[2]), determinant(y[1], x[2])])
        denominator = mean([determinant(x[0], y[1]), determinant(y[0], x[1])])
        cross.append((numerator, denominator))
    assert sum(a[0] > 0 for a, _ in cross) == 11 and sum(a[1] < 0 for a, _ in cross) == 17
    numerator, denominator = [mean(entries) for entries in zip(*cross)]
    check_bounds(numerator, 10**16, -131388, -131384)
    check_bounds(denominator, 10**16, -324364, -324357)
    print('8 positive Pfaffians, 32 time origins, 31/32 trajectories accepted.')
    print('Distinct-chain numerator signs: 11 positive and 17 negative.')


if __name__ == '__main__':
    main()
