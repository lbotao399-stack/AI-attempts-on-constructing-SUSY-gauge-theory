"""Replay field, source-origin and chain averages at the two matched bare masses."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import ceil, comb, floor
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_rhmc_ward_first_batches import mean, read_rows
from check_rhmc_ward_matched_endpoints import interval_ratio, secant
from check_rhmc_ward_multiperiod import cross
from check_ward_six_trace_fit import spectator_rows, three_row_cost
from check_ward_thermal_planes import load, read_planes, read_receipt
from check_winding_origins import determinant, difference, times


def outward(box, units):
    return floor(units*box[0]), ceil(units*box[1])


def average(records):
    return [tuple(mean(values) for values in zip(*rows,strict=True))
            for rows in zip(*records,strict=True)]


def field_rows(raw, origin, mass, plaquette):
    planes = read_planes(raw,origin,mass=mass,period=36)
    direct = read_rows(dict(ward=raw,origin=origin),36,F(1,100))
    rows = list(map(list,spectator_rows(planes)))
    converted, = [line.split() for line in raw.splitlines() if line.startswith('converted ')]
    assert all(abs(F(x)-F(plaquette)) < F(1,10**10) for x in converted[3:5])
    for spin,row in enumerate(rows[:2]):
        for col,(lo,hi) in enumerate(row):
            a,b = direct[col][spin]
            row[col] = max(lo,a), min(hi,b)
            assert row[col][0] <= row[col][1]
    return rows


def fields(data):
    parents = load('rhmc_ward_continued_fields.json.xz')['starts']
    jobs = set()
    checkpoints = set()
    panel, accept = {}, {}
    for ch,sg in product(range(8),(-1,1)):
        side = 'plus' if sg == 1 else 'minus'
        name = f'b08-hold03-36-{ch}-{side}'
        entry = data['receipts'][name]
        parent,*origins = read_receipt(parents[f'b08-abs02-36-{ch}'])
        assert 'type = rhmc, mass = -0.000386,' in '\n'.join(parent['diagnostics'])
        assert all(r['sha256']==parent['sha256'] for r in origins)
        assert entry['job'] not in jobs
        jobs.add(entry['job'])
        raw = entry['raw'].encode()
        assert sha256(raw).hexdigest()==entry['sha']
        lines=raw.splitlines(keepends=True)
        assert all(line.endswith(b'\n') and sha256(line).hexdigest()==h
                   for line,h in zip(lines,entry['lines'],strict=True))
        state,cores,seconds=entry['account'].split('|')
        assert cores=='32' and int(seconds)>0
        if entry['exit']=='0':
            assert state=='COMPLETED' and len(lines)==5
        else:
            assert entry['exit'] in ('124','137','143') and state in ('FAILED','TIMEOUT','CANCELLED')
        header,*batches = map(json.loads,lines)
        assert header == dict(period=36,seed=3103600+20*ch,sign=sg,
                              input_sha256=parent['sha256'],steps=7,batches=4)
        panel[ch,sg],accept[ch,sg]=[],[]
        for j,record in enumerate(batches):
            label='m-0.000386' if sg>0 else 'm0.000386'
            assert record['batch']==j and record['configuration'].endswith(f'{label}n{7*(j+1)}')
            assert len(record['plaquette'])==7 and all(-1<=x<=1 for x in record['plaquette'])
            assert re.fullmatch('[0-9a-f]{64}',record['sha256']) and 0<=record['accepted']<=7
            assert record['sha256'] not in checkpoints
            checkpoints.add(record['sha256'])
            readings=record['ward']
            assert set(map(int,readings))=={j+9*q for q in range(4)}
            panel[ch,sg].append([field_rows(readings[str(j+9*q)],j+9*q,F(sg,2592),record['plaquette'][-1])
                                 for q in range(4)])
            accept[ch,sg].append(record['accepted'])
    assert len(data['receipts']) == len(jobs) == 16
    assert len(checkpoints) == 55
    assert sum(sum(counts) for counts in accept.values()) == 383
    for script in data['drivers'].values():
        assert sha256(script['source'].encode()).hexdigest()==script['sha']
    return panel,accept


def full_columns(rows):
    return list(zip(*rows[:2],strict=True))


def fit(rows):
    # The same-spin triple has full = electric + magnetic in all three columns.
    # Its optimal error is zero if the two projected coefficient rows span the plane.
    for spin in range(2):
        minor = determinant(rows[2+spin][:2],rows[4+spin][:2])
        assert minor[0]*minor[1]>0
    costs = [three_row_cost([rows[i] for i in subset]) for subset in combinations(range(6),3)
             if subset not in ((0,2,4),(1,3,5))]
    return tuple(map(max,zip(*costs,strict=True)))


def determinants(basis):
    cols = list(map(full_columns,basis))
    c,t,s = full_columns(average(basis))
    repeated = determinant(t,s),determinant(c,t)
    distinct = tuple(map(mean,zip(*cross(cols),strict=True)))
    return repeated,distinct


def prefix(panel,accept,n):
    chains=[ch for ch in range(8) if min(len(panel[ch,sg]) for sg in (-1,1))>=n]
    if len(chains)<2:
        return chains,None
    results=[]
    for sg in (-1,1):
        basis=[average([r for origins in panel[ch,sg][:n] for r in origins]) for ch in chains]
        rows=average(basis)
        error=fit(rows)
        three=three_row_cost([rows[i] for i in (0,3,5)])
        both=determinants(basis)
        accepted=sum(sum(accept[ch,sg][:n]) for ch in chains)
        results.append((accepted,outward(error,10**12),outward(three,10**12),
                        [outward(x,10**18) for pair in both for x in pair],both))
    slopes=[outward(secant(interval_ratio(*low),interval_ratio(*high)),10**4)
            for low,high in zip(results[0][-1],results[1][-1],strict=True)]
    return chains,([item[:-1] for item in results],slopes)


def origin_response(panel, low=-1, high=1):
    # Reweight the four time origins identically on both masses and both histories.
    quadratic={}
    for sg in (low, high):
        cols=[[full_columns(row) for row in panel[ch,sg][0]] for ch in range(8)]
        for q,r in product(range(4),repeat=2):
            pairs=[(determinant(left[q][1],right[r][2]),determinant(left[q][0],right[r][1]))
                   for i,left in enumerate(cols) for j,right in enumerate(cols) if i!=j]
            quadratic[sg,q,r]=tuple(map(mean,zip(*pairs,strict=True)))
    assert all(box[1]<0 for v in quadratic.values() for box in v) or all(
        mean([quadratic[sg,q,r][col],quadratic[sg,r,q][col]])[1]<0
        for sg,q,r,col in product((low, high),range(4),range(4),range(2)))
    corners=[]
    for q in range(4):
        slope = difference(interval_ratio(*quadratic[high,q,q]), interval_ratio(*quadratic[low,q,q]))
        corners.append(outward([F(2592,high-low)*bound for bound in slope],10**5))
    # Symmetrizing the four indices gives the degree-four Bernstein coefficients
    # of the cross-multiplied ratio difference on the probability simplex.
    numer={}
    for indices in combinations_with_replacement(range(4),4):
        vals=[]
        for a,b,c,d in permutations(indices):
            vals.append(difference(times(quadratic[high,a,b][0],quadratic[low,c,d][1]),
                                   times(quadratic[low,a,b][0],quadratic[high,c,d][1])))
        numer[indices]=mean(vals)
    by_count=[(min(v[0] for key,v in numer.items() if key.count(1)==j),
               max(v[1] for key,v in numer.items() if key.count(1)==j)) for j in range(5)]
    assert all(by_count[j][0]>0 for j in (0,1)) and all(by_count[j][1]<0 for j in (3,4))
    units=10**7
    def endpoint(side):
        lo,hi=0,units
        while hi-lo>1:
            h=(lo+hi)//2
            value=sum(comb(4,j)*h**j*(units-h)**(4-j)*by_count[j][side] for j in range(5))
            if value>0:
                lo=h
            else:
                hi=h
        return (lo,hi)[side]
    return corners,(endpoint(0),endpoint(1))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    data=load('ward_rotating_endpoints36.json.xz')
    panel,accept=fields(data)
    result=[prefix(panel,accept,n) for n in range(1,5)]
    response=origin_response(panel)
    assert [len(chains) for chains, values in result] == [8, 8, 6, 2]
    assert [values[1][1] for chains, values in result] == [(6644, 6995), (7921, 8292), (8578, 8790), (8645, 8802)]
    assert response[1] == (6345567, 9590713)
    print(result)
    print(response)
