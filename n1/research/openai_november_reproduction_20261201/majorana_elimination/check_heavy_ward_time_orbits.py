"""Compute the complete period-36 orbit and all four-origin coset pairs."""
from fractions import Fraction
from itertools import product
import json
import lzma
import math
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from check_heavy_ward_reflection import difference, estimates, half, intersects, mean, read, readings, times

def load(name):
    return json.loads(lzma.decompress((here/name).read_bytes()))

def average(planes, origins, aligned):
    keys = planes[0]
    return {key:tuple(mean([planes[(h-int(aligned and key[0]==1))%36][key][j]
                            for h in origins]) for j in (0,1)) for key in keys}

def outward(x, scale):
    return math.floor(x[0]*scale),math.ceil(x[1]*scale)

def budgets(rows, total):
    for i in range(3):
        assert intersects(mean([row[i] for row in rows]),total[i])
    signed = [row[1] for row in rows]
    low = min(x[0] for x in signed)
    high = max(x[1] for x in signed)
    positive = sum(x[0]>0 for x in signed)
    negative = sum(x[1]<0 for x in signed)
    # Coherent bounds on the conditional variance over the 81 pairs of
    # cosets, relative to the exact mean enclosed by the full-orbit read.
    squares = []
    for a,b in signed:
        lo,hi = a-total[1][1], b-total[1][0]
        squares.append((0 if lo<=0<=hi else min(lo*lo,hi*hi), max(lo*lo,hi*hi)))
    absolute = mean([(0 if lo<=0<=hi else min(abs(lo),abs(hi)),max(abs(lo),abs(hi))) for lo,hi in signed])
    absolute_raw = mean([(0 if lo<=0<=hi else min(abs(lo),abs(hi)),max(abs(lo),abs(hi)))
                         for ((lo,hi),_,_) in rows])
    raw_counts = (sum(v[0][0]>0 for v in rows),sum(v[0][1]<0 for v in rows))
    return (positive,negative,outward((low,high),10**26),outward(mean(squares),10**52),
            outward(absolute,10**26),outward(absolute_raw,10**26),raw_counts)

def full_orbit_pulse(measured):
    # Divide the analytic field's two slopes by 2*kappa*B^2*f (negative).
    # The ordered electric/magnetic mixed entries vanish on this field.
    ratio = Fraction(1,4096)
    electric = Fraction(-27,5)
    def exact(a,b):
        return (a,a),(b,b)
    full = exact((1-electric)*(1-ratio),-(1+electric)*(1+ratio))
    diagonal = exact(-(1+electric)*(1-ratio),(1-electric)*(1+ratio))
    def contrast(x,y):
        return half(difference(times(x[1],y[0]),times(x[0],y[1])))
    v,d,o,_ = measured
    even = mean([contrast(full,d),contrast(v,diagonal)])
    odd = half(contrast(full,o))
    boxes = [outward(x,10**18) for x in (even,odd)]
    assert boxes == [(-74305,37568),(205187,242476)]
    assert odd[0]>max(abs(x) for x in even)
    print('full-origin Cartan/measured pair in analytic field units x 10^18:',*boxes)

def main():
    source = load('heavy_ward_reflection.json.xz')['36']
    additional = load('heavy_ward_time_orbits.json.xz')
    assert len(source)==len(additional)==2
    all_fields = []
    for run, extra in zip(source,additional,strict=True):
        assert run['seed']==extra['seed'] and run['field_sha256']==extra['field_sha256']
        assert '0' not in run['origins'] and set(extra['origins']).isdisjoint({'0',*run['origins']})
        data={'0':run['ward'],**run['origins'],**extra['origins']}
        assert set(data)=={str(h) for h in range(36)}
        origins = {}
        for h in range(36):
            p,r,_ = read(data[str(h)],36,h)
            readings(p,r)
            origins[h]=p
        fixed = average(origins,range(36),False)
        aligned = average(origins,range(36),True)
        assert fixed==aligned
        all_fields.append((origins,readings(fixed)))
    full_orbit_pulse(all_fields[1][1])
    first, second = [row[0] for row in all_fields]
    single = estimates(readings(average(first,[14],True)),readings(average(second,[13],True)))
    four = readings(average(second,range(0,36,9),True))
    four_self = estimates(four,four)
    for row,expected in [(single,[(-32118,-31788),(128538,128689)]),
                         (four_self,[(-10875,-10742),(-12086,-12020)])]:
        assert [outward(x,10**26) for x in row[1:]] == expected
        even,odd = row[1:]
        assert max(abs(x) for x in even)<min(abs(x) for x in odd) and odd[0]*odd[1]>0
    result = estimates(all_fields[0][1],all_fields[1][1])
    assert [outward(x,10**26) for x in result] == [(4830,4923),(4910,4945),(-57,-45)]
    print('72 original certified reads; full-orbit raw, diagonal, correction x 10^26:',
          *(outward(x,10**26) for x in result))
    for aligned in (False,True):
        sets = [[readings(average(origins,range(j,36,9),aligned)) for j in range(9)]
                for origins,_ in all_fields]
        pairs = [estimates(left,right) for left,right in product(*sets)]
        counts = budgets(pairs,result)
        expected = ((45,36,(-70799,89129),(837423959,843286920),(22292,22376),(23485,23749),(47,34))
                    if aligned else
                    (44,37,(-64717,91038),(947821566,954318096),(24195,24285),(25685,25979),(41,40)))
        assert counts == expected
        print('aligned' if aligned else 'fixed', 'diagonal signs, range, variance, mean absolute diagonal, mean absolute raw, raw signs:', *counts)

if __name__=='__main__':
    main()
