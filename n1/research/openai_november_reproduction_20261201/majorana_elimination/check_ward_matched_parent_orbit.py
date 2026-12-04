"""Replay every temporal origin on the unchanged parent used by the matched Ward panel."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import lzma

from check_heavy_ward_reflection import intersects, readings
from check_ward_matched_large_clocks import (
    F, center_rows, certified, certified_planes, decimal_bounds, determinant,
    matched_fields, mean, mean_rows, packet_pins, signed_product_clock_bound,
)

here = Path(__file__).resolve().parent


def pinned(name, digest):
    packed = (here/name).read_bytes()
    assert sha256(packed).hexdigest() == digest
    return json.loads(lzma.decompress(packed))


def parent_measurements(period, chain, sign, matched, extension):
    suffix = 'minus' if sign < 0 else 'plus'
    stem, stride, shards, cores = {42: ('match',7,6,16), 48: ('queue',6,10,24)}[period]
    name = f'b08-{stem}04-{period}-{chain}-{suffix}'
    header, field, *initial = map(json.loads, matched['runs'][name]['raw'].splitlines())
    assert field['accepted'] == 0
    assert [r['origin'] for r in initial] == list(range(0,period,stride))
    assert all(r['field_sha256'] == field['sha256'] for r in initial)
    if period == 42:
        # The stored plaquette header changes. The link payload identity is
        # certified by parent_link_replay in check_ward_matched_large_clocks.
        assert header['input_sha256'] == 'c9fff08366b2b3ef2ca53ab48eccb28ed5dca5fe90442530955f450763c73d95'
        assert field['sha256'] == 'b8afaf31cfb1ba802b6548205f159ceae85f7b8ea873a7e552c40b40761fe829'
    else:
        assert header['input_sha256'] == field['sha256']
    missing = [j for j in range(period) if j%stride]
    records = list(initial)
    jobs = set()
    for shard in range(shards):
        run = extension['runs'][f'b08-fullparent04-{period}-{suffix}-{shard}']
        job,state,cpus,seconds = run['account'].split('|')
        assert job not in jobs and state == 'COMPLETED' and int(cpus) == cores and int(seconds)>0
        jobs.add(job)
        assert run['exit'] == '0' and sha256(run['raw'].encode()).hexdigest() == run['digest']
        rows = list(map(json.loads, run['raw'].splitlines()))
        assert [r['origin'] for r in rows] == missing[shard::shards]
        assert all(r['field_sha256'] == header['input_sha256'] for r in rows)
        records.extend(rows)
    assert sorted(r['origin'] for r in records) == list(range(period))
    planes, direct = {}, {}
    target = period//3
    for r in records:
        j = r['origin']
        direct[j] = certified(r['ward'], j, period, sign)
        planes[j] = certified_planes(r['ward'], F(sign,2592), range(-target,period-target))
        readings(planes[j],direct[j])
    return planes, direct


def verify_reciprocity(planes, period):
    target = period//3
    for h,j,spin,x,y in product(range(period),range(1,period),(-1,1),'EB','EB'):
        re,im = planes[h][j-target,spin,x,y]
        other_re,other_im = planes[(h+j)%period][period-j-target,-spin,y,x]
        assert intersects(re, other_re)
        assert intersects(im, (-other_im[1],-other_im[0]))


def replay42():
    matched = pinned('ward_matched_clocks42.json.xz',packet_pins[42])
    extra = pinned('ward_matched_parent_orbit42.json.xz',
                   'e13f3258ceaeebaa51e9dfc928113f7d710e4aecf5dd6a06b4da0da7489410e4')
    assert len({rec['account'].split('|')[0] for rec in extra['runs'].values()}) == len(extra['runs']) == 12
    for sign in (-1,1):
        planes,direct = parent_measurements(42,0,sign,matched,extra)
        verify_reciprocity(planes,42)
        defect = F(303,10**28)
        for stride in (7,1):
            rows = center_rows(mean_rows([direct[h] for h in range(0,42,stride)]),defect)
            numerator = decimal_bounds(determinant(rows[1],rows[2]),10**18)
            denominator = decimal_bounds(determinant(rows[0],rows[1]),10**18)
            assert denominator[0]>0
            if stride == 7:
                assert numerator[1] < 0
            else:
                assert numerator[0] > 0
            print(42,sign,'origin stride',stride,'numerator and denominator',numerator,denominator)
        fields = matched_fields(42,matched,sign)[0]
        allowance = 4*36*105*defect
        for k in fields[0]:
            lo,hi = mean([p[k][0] for p in planes.values()])
            fields[0][k] = lo-allowance, hi+allowance
        old, _ = signed_product_clock_bound(fields)
        assert max(old)>0
        upper,linear = signed_product_clock_bound(
            fields,(8,17,19,20),(10,132839,209577,283544))
        assert max(upper) < -F(3690,10**18) and linear < F(3870,10**9)
        q = F(9,10**10)
        assert linear*q + 4*q*q < F(3690,10**18) and q*q > 3*F(5,10**10)**2
        print(42,sign,'new four-clock upper bounds',
              [decimal_bounds((v,v),10**18) for v in upper],
              'single-history linear cost', decimal_bounds((linear,linear),10**12))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    replay42()
