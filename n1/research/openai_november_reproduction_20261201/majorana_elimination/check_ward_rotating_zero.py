"""Replay the three matched sea and valence masses on the same eight parent fields."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_ward_rotating_endpoints import average, field_rows, fields, origin_response, outward
from check_ward_thermal_planes import load, read_receipt
from check_winding_origins import add, difference, times


def zero_rows(data):
    starts = load('rhmc_ward_continued_fields.json.xz')['starts']
    panel = {}
    jobs = set()
    for chain in range(8):
        name = f'b08-holdzero03-36-{chain}'
        entry = data['receipts'][name]
        assert entry['exit'] == '0' and entry['count'] == 2
        state, cores, elapsed = entry['account'].split('|')
        assert state == 'COMPLETED' and cores == '32' and int(elapsed) > 0
        assert entry['job'] not in jobs
        jobs.add(entry['job'])
        raw = entry['raw'].encode()
        assert len(raw) == entry['length'] and sha256(raw).hexdigest() == entry['sha']
        header, record = map(json.loads, raw.splitlines())
        parent, *_ = read_receipt(starts[f'b08-abs02-36-{chain}'])
        assert header == dict(period=36, seed=3103600+20*chain, sign=0,
                              input_sha256=parent['sha256'], steps=7, batches=1)
        assert record['batch'] == 0 and record['configuration'].endswith('m-0.000000n7')
        assert len(record['plaquette']) == 7 and all(-1 <= x <= 1 for x in record['plaquette'])
        assert 0 <= record['accepted'] <= 7 and re.fullmatch('[0-9a-f]{64}', record['sha256'])
        assert set(record['ward']) == {'0', '9', '18', '27'}
        panel[chain] = [field_rows(record['ward'][str(h)], h, Fraction(0), record['plaquette'][-1])
                        for h in (0, 9, 18, 27)]
    assert len(jobs) == len(data['receipts']) == 8
    for value in data['drivers'].values():
        assert sha256(value['source'].encode()).hexdigest() == value['sha']
    repairs = {}
    for line in data['repair'].splitlines():
        if line.strip():
            job, status, duplicate, seed, source, binary = line.split()
            assert status == '0' and job == duplicate
            assert source == '12af9f61277c067bec685b2c8245486d7da95e328ed1fc874194308a7a026961'
            assert binary == '3615c20c2f1a1231d91348b9dc597bb9d9e0fc66b25cfa99ca67f550b4fd5408'
            assert job not in repairs
            repairs[job] = int(seed)
    assert repairs == {data['receipts'][f'b08-holdzero03-36-{ch}']['job']:3103600+20*ch for ch in range(4)}
    return panel


def sharp_ratio(fields):
    """Extrema of the distinct-chain ratio over the direct and plane row boxes."""
    cols = [row[:2] for row in fields]
    count = len(cols)
    zero = (0, 0)

    def pair_sums(rows):
        top, bottom = zero, zero
        for i, left in enumerate(rows):
            for j, right in enumerate(rows):
                if i == j:
                    continue
                top = add(top, difference(times(left[0][1], right[1][2]),
                                          times(left[1][1], right[0][2])))
                bottom = add(bottom, difference(times(left[0][0], right[1][1]),
                                                times(left[1][0], right[0][1])))
        return top, bottom

    top, bottom = pair_sums(cols)
    assert bottom[0] * bottom[1] > 0
    signs = {}
    for i in range(count):
        def others(spin, channel):
            return tuple(sum(row[spin][channel][side] for j, row in enumerate(cols) if j != i)
                         for side in (0, 1))
        for spin in (0, 1):
            opposite = 1-spin
            orient = 1 if spin == 0 else -1
            def oriented(channel, multiplier):
                lo, hi = others(opposite, channel)
                return (lo, hi) if orient*multiplier == 1 else (-hi, -lo)
            derivatives = ((zero, oriented(1, 1)),
                           (oriented(2, 1), oriented(0, -1)),
                           (oriented(1, -1), zero))
            for col, (dtop, dbottom) in enumerate(derivatives):
                score = difference(times(dtop, bottom), times(dbottom, top))
                signs[i, spin, col] = 1 if score[0] > 0 else -1 if score[1] < 0 else 0
    ambiguous = [coord for coord, sign in signs.items() if sign == 0]
    def corner(side, bits):
        choices = dict(zip(ambiguous, bits, strict=True))
        selected = [[[None]*3 for _ in range(2)] for _ in range(count)]
        for coord, sign in signs.items():
            i, spin, col = coord
            edge = side if sign == 1 else 1-side if sign == -1 else choices[coord]
            x = cols[i][spin][col][edge]
            selected[i][spin][col] = x, x
        num, den = pair_sums(selected)
        return num[0]/den[0]
    return tuple(reduce(corner(side, bits) for bits in product((0,1), repeat=len(ambiguous)))
                 for side, reduce in enumerate((min, max)))


def response(panel, zeros, chains, quarters):
    ratios = []
    for sign in (-1, 0, 1):
        rows = []
        for ch in chains:
            table = zeros[ch] if sign == 0 else panel[ch, sign][0]
            rows.append(average([table[q] for q in quarters]))
        ratios.append(sharp_ratio(rows))
    slopes = [outward(tuple(2592*x for x in difference(b, a)), 10**5)
              for a, b in zip(ratios, ratios[1:])]
    chord = tuple(x/2 for x in add(ratios[0], ratios[2]))
    return slopes, outward(difference(ratios[1], chord), 10**9)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    endpoints, _ = fields(load('ward_rotating_endpoints36.json.xz'))
    zeros = zero_rows(load('ward_rotating_zero36.json.xz'))
    corners = []
    for q in range(4):
        lo, hi = [sharp_ratio([endpoints[ch, sign][0][q] for ch in range(8)])
                  for sign in (-1, 1)]
        corners.append(outward([1296*x for x in difference(hi, lo)], 10**5))
    assert corners == [(91198, 92430), (-304886, -252387), (36340, 37811), (82858, 83826)]
    print('Single-origin endpoint secants in units of 1e-5:', corners)

    for ch, rows in zeros.items():
        endpoints[ch,0] = [rows]
    zero_windows = [origin_response(endpoints, lo, hi)[1] for lo,hi in ((-1,0),(0,1))]
    assert zero_windows == [(5913949, 9676293), (5937505, 9671642)]
    print('Ray zero envelopes in units of 1e-7:', zero_windows)
    assert response(endpoints, zeros, range(8), range(4)) == ([(67074, 69266), (67155, 69293)], (-4278, 4071))
    for chains in (tuple(range(4)), tuple(range(8))):
        for quarters in (tuple(range(4)), (0,), (1,), (2,), (3,)):
            print(chains, quarters, response(endpoints, zeros, chains, quarters))
