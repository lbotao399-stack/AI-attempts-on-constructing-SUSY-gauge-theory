"""Check the displaced Ward norms at all 36 origins of the three calibration fields."""
from fractions import Fraction
from hashlib import sha256
import json
from math import ceil, isqrt

from check_ward_earlier_planes import clock_samples, diagonal, fixed_readings, outward, validated_origin
from check_ward_one_clock_sign import price
from check_ward_thermal_planes import load, read_receipt
from check_rhmc_ward_first_batches import mean
from check_winding_origins import add, difference, determinant, times


def complete():
    pilot = clock_samples()
    direct = load('rhmc_ward_continued_fields.json.xz')['orbits']
    central = load('ward_thermal_planes_full36.json.xz')
    archive = load('ward_earlier_planes_full36.json.xz')
    result, jobs = {}, set()
    for chain in (1, 4, 6):
        digest, by_time = pilot[chain]
        extra = [h for h in range(36) if h not in by_time]
        refs = {}
        for j in range(4):
            fst = read_receipt(direct[f'b08-orb03-{chain}-{j}'])
            snd = read_receipt(central[f'b08-orbitA03-36-{chain}-{j}'])
            for h, a, b in zip(extra[j::4], fst, snd, strict=True):
                assert h == a['origin'] == b['origin']
                assert digest == a['field_sha256'] == b['field_sha256']
                refs[h] = a['ward'], b['ward']
        for shard in range(8):
            record = archive[f'b08-earlierfull03-36-{chain}-{shard}']
            assert record['job'] not in jobs
            jobs.add(record['job'])
            if record['exit'] == '0':
                assert record['account'].startswith('COMPLETED|16|')
                rows = read_receipt(record)
            else:
                assert record['exit'] == '124' and record['account'].startswith('FAILED|16|')
                assert sha256(record['raw'].encode()).hexdigest() == record['sha']
                rows = list(map(json.loads,record['raw'].splitlines()))
                assert len(rows) == 3
                last = archive[f'b08-earlierlast03-36-{chain}-{shard}']
                assert last['job'] not in jobs and last['exit'] == '0' and last['account'].startswith('COMPLETED|16|')
                jobs.add(last['job'])
                single, = read_receipt(last)
                rows.append(single)
            for h, row in zip(extra[shard::8], rows, strict=True):
                assert h == row['origin'] and row['field_sha256'] == digest and h not in by_time
                by_time[h] = validated_origin(h, row['ward'], *refs[h])
        assert set(by_time) == set(range(36))
        result[chain] = {key: mean([row[key] for row in by_time.values()]) for key in by_time[0]}
    assert len(archive) == len(jobs) == 31
    return result


def verify():
    plane, direct = fixed_readings(complete())
    a = difference(*direct[1])
    s = add(*direct[1])
    b = -s[1], -s[0]
    width = Fraction(1,10**8)
    a0, a1 = a[0]-2*width, a[1]+2*width
    b0, b1 = b[0]-2*width, b[1]+2*width
    (e0,e1), (w0,w1) = diagonal(plane,-1,1)
    c = a0/b1
    assert min(a0, b0, e0-width, w0-width) > 0
    assert Fraction(1,32) < c < a1/b0 < 1
    assert Fraction(1,4) < b0**2/((e1+width)*(w1+width))
    assert b1**2 < (e0-width)*(w0-width)
    excess = price(c)[1]
    upper = (excess*(w1+width-b0**2/(e1+width)) - a0*b0/(e1+width))*b0/2
    assert ceil(upper*10**18) == -1350823
    bounds = []
    norms = [diagonal(plane, -r, 1) for r in (1,3,5,7,9)]
    assert all(v[0] > width for pair in norms for v in pair)
    for k in range(1,6):
        se, sw = [sum(1/(v[1]+width) for v in series) for series in zip(*norms[:k], strict=True)]
        tau = max(map(abs, direct[1][0]))+width
        eta_squared = 4*tau**2/(b0**4*se*sw)
        bounds.append(ceil(10**6*eta_squared))
        if k == 2:
            eta = Fraction(isqrt(ceil(eta_squared*10**16)-1)+1, 10**8)
            assert eta_squared <= eta**2 and eta == Fraction(84449789,10**8)
            assert ceil(-10**18*(1-eta)*b0**3*se/2) == -1682953
    assert bounds == [1116108,713177,642990,625140,620735]

    # Positive diagonal masses at q=1,1/3 fit the residual two moments.
    tail = Fraction(1,10**7)
    for late, early in zip(*norms[:2], strict=True):
        late0, late1 = late[0]-width-2*tail, late[1]+width-2*tail
        early0, early1 = early[0]-width-5*tail/256, early[1]+width-5*tail/256
        assert 0 < late0 < late1 < early0 < early1 < 9*late0
    for node, other in ((8,16), (16,8)):
        assert (other**12*b1+a1)/(abs(other**12-node**12)*(node**2-1)) < tail

    p = determinant(direct[1], direct[2])
    delta = determinant(direct[0], direct[1])
    assert outward(p,10**18) == (-1063359,-1062466)
    assert outward(delta,10**18) == (-406703,-405704)
    assert outward(times(p,(1/delta[1],1/delta[0])),10**5) == (261239,262103)
    reverse = [outward(x,10**12) for x in diagonal(plane,-1,-1)]
    assert reverse == [(-49368,-49357),(-103680,-103614)]
    defect = difference(times(norms[1][1],norms[1][1]), times(norms[0][1],norms[2][1]))
    assert outward(defect,10**18) == (145150199,145168042)
    print('full orbit: 10^18 sharp one-clock upper, squared reciprocal ratios in millionths',ceil(upper*10**18),bounds)
    print('P and delta x 10^18',outward(p,10**18),outward(delta,10**18))
    print('reverse E and ww x 10^12 at t-1', reverse)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    verify()
