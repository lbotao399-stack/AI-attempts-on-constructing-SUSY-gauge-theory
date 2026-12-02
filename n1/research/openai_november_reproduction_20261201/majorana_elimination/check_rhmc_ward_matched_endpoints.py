"""Replay every balanced prefix of the matched sea-and-valence endpoint campaign."""
import json
import lzma
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from check_rhmc_ward_first_batches import mean, mean_rows
from check_rhmc_ward_multiperiod import cross, decimal_bounds, measurements


def load(name):
    return json.loads(lzma.decompress((here/name).read_bytes()))


def interval_ratio(numerator, denominator):
    assert denominator[0]*denominator[1] > 0
    values = [x/y for x in numerator for y in denominator]
    return min(values), max(values)


def secant(lower, upper):
    return 1296*(upper[0]-lower[1]), 1296*(upper[1]-lower[0])


def aggregate(fields):
    pairs = cross(fields)
    numerator, denominator = (mean(col) for col in zip(*pairs, strict=True))
    return numerator, denominator, interval_ratio(numerator, denominator)


def headers(run, sign, count):
    records = [json.loads(line) for line in run['raw'].splitlines()]
    init = records[0].copy()
    if sign == 1:
        assert init.pop('mass') == '1/2592'
    mass = sign/2592
    for batch in range(count):
        header, *origins = records[1+5*batch:6+5*batch]
        sea = [s.split('mass = ')[1].split(',')[0] for s in header['diagnostics']
               if 'type = rhmc, mass = ' in s]
        assert sea == [format(mass,'.6f')]
        assert any('type = gauge, beta = 14.334076' in s for s in header['diagnostics'])
        for r in origins:
            lines = [s.split() for s in r['ward'].splitlines()]
            for tag, labels in [('solve',range(4)),('row',range(3))]:
                selected = [s for s in lines if s[0]==tag]
                assert [int(s[2]) for s in selected] == list(labels)
                assert all(float(s[1]) == mass for s in selected)
            residuals = [s for s in lines if s[0]=='cert_residual']
            assert [int(s[1]) for s in residuals] == list(range(4))
            assert all(0 <= float.fromhex(s[2]) < 1e-13 for s in residuals)
    return init


def replay():
    older = load('rhmc_ward_multiperiod.json.xz')
    assert older['mass'] == '-1/2592'
    lower = [r for r in older['runs'] if r['period']==36 and r['chain']<4]
    pkg = load('rhmc_ward_matched_endpoints.json.xz')
    upper = pkg['runs']
    assert [r['chain'] for r in lower] == [r['chain'] for r in upper] == list(range(4))
    assert [r['job'] for r in upper] == [6078179,6078180,6078181,6078182]
    assert len({r['job'] for r in lower+upper}) == 8
    template = pkg['template']
    neg = format(-1/2592,'.17g')
    assert template.count(neg) == 3
    assert all(line in template for line in (f' mass = {neg}',f'eva:mass = {neg}',f'mes:mass = {neg}'))
    # The staged upper driver substituted all three sea-side template slots.
    assert all(line.strip() in [s.strip() for s in template.splitlines()]
               for line in ('n = 1','d = 4','tlen = 0.12','steps = 6','steps = 3'))
    for lo,hi in zip(lower,upper,strict=True):
        assert headers(lo,-1,5) == headers(hi,1,5)
    rows = [[measurements(r,36,5) for r in runs] for runs in (lower,upper)]
    assert len({digest for side in rows for _,digests,_ in side for digest in digests}) == 40
    for count in range(1,6):
        fields = [[mean_rows(f[:count]) for f,_,_ in side] for side in rows]
        lo,hi = (aggregate(side) for side in fields)
        ratio_slope = secant(lo[2],hi[2])
        deletion = []
        for omitted in range(4):
            left,right = (aggregate([f for i,f in enumerate(side) if i!=omitted])[2] for side in fields)
            deletion.append(decimal_bounds(secant(left,right),10**5))
        values = {
            'count': count,
            'accepted': [sum('Configuration accepted.' in msg
                             for r in runs for line in r['raw'].splitlines()[1:1+5*count:5]
                             for msg in json.loads(line)['diagnostics']) for runs in (lower,upper)],
            'numerator': [decimal_bounds(side[0],10**18) for side in (lo,hi)],
            'denominator': [decimal_bounds(side[1],10**18) for side in (lo,hi)],
            'ratio': [decimal_bounds(side[2],10**8) for side in (lo,hi)],
            'secant': decimal_bounds(ratio_slope,10**5),
            'delete_one_secants': deletion,
        }
        assert values['secant'] == [(128519,138040), (105584,111082), (105657,111099),
                                    (101379,106578), (97699,102782)][count-1]
        assert values['accepted'] == [[16,16],[32,32],[47,47],[63,63],[77,77]][count-1]
        assert all(col[1]<0 for col in values['numerator']+values['denominator'])
        if count==5:
            assert values['ratio'] == [(41421575,41423576),(41498960,41500882)]
            assert [v[1]<0 for v in deletion] == [False,True,False,True]
        print(json.dumps(values))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    replay()
