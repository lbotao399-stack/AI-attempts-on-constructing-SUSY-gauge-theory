"""Reconstruct ordered thermal current matrices and screen a convex family of fields."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
import lzma
from math import ceil
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from check_heavy_ward_reflection import box, intersects, readings
from check_rhmc_ward_continued_fields import certified, read_receipt
from check_rhmc_ward_first_batches import mean, read_rows
from check_ward_neighbor_squares import square_coefficients, upper_endpoint


def load(path):
    return json.loads(lzma.decompress((here/path).read_bytes()))


def read_planes(field, origin, ref=None, mass=Fraction(-1,2592), period=36):
    if mass == Fraction(-1,2592):
        direct = certified(field,origin,period,-1)
    else:
        lines = [line.split() for line in field.splitlines()]
        assert [(int(v[1]),int(v[2])) for v in lines if v[0]=='converted'] == [(period, origin)]
        for tag,expected in [('solve',range(4)),('row',range(3))]:
            group = [v for v in lines if v[0] == tag]
            assert [int(v[2]) for v in group] == list(expected)
            assert all(float(v[1]) == float(mass) for v in group)
        residuals = [v for v in lines if v[0] == 'cert_residual']
        assert [int(v[1]) for v in residuals] == list(range(4))
        assert all(0 <= float.fromhex(v[2]) < 1e-13 for v in residuals)
        direct = read_rows(dict(ward=field,origin=origin),period,Fraction(1,100))
    if ref is not None:
        assert all(intersects(first,second) for line,other in zip(direct,ref,strict=True)
                   for first,second in zip(line,other,strict=True))
    planes = certified_planes(field, mass, (-1, 0, 1))
    readings(planes, direct)
    return {key: value[0] for key, value in planes.items()}


def certified_planes(field, mass, shifts):
    solves, planes = [], {}
    for line in field.splitlines():
        tag,*v = line.split()
        if tag=='plane_solve':
            label,col,iterations,residual,norm = v
            assert float(label)==float(mass) and int(iterations)>0
            assert float(residual)<=1e-13*float(norm)
            solves.append(int(col))
        elif tag=='cert_plane_gram':
            label,lag,spin,sink,source = v[:5]
            assert float(label)==float(mass)
            key = int(lag),int(spin),sink,source
            assert key not in planes
            planes[key]=box(v[5:7]),box(v[7:9])
    assert solves == list(range(4)) and set(planes) == set(product(shifts, (-1, 1), 'EB', 'EB'))
    return planes


def field_means(complete=False):
    old = load('rhmc_ward_continued_fields.json.xz')
    pilot = load('ward_thermal_planes36.json.xz')
    extension = load('ward_thermal_planes_full36.json.xz') if complete else {}
    all_fields, jobs=[],set()
    for chain in range(8):
        header,*quarter = read_receipt(old['starts'][f'b08-abs02-36-{chain}'])
        digest=header['sha256']
        refs={r['origin']:certified(r['ward'],r['origin'],36,-1) for r in quarter}
        assert sorted(refs)==[0,9,18,27] and all(r['sha256']==digest for r in quarter)
        receipt=pilot[f'b08-diagonal03-36-{chain}-0']
        assert receipt['job'] not in jobs and receipt['exit']=='0' and receipt['account'].split('|')[1]=='7'
        jobs.add(receipt['job'])
        raw=read_receipt(receipt)
        assert [r['origin'] for r in raw]==sorted(refs)
        by_time={}
        for r in raw:
            assert r['field_sha256']==digest
            h=r['origin']
            by_time[h]=read_planes(r['ward'],h,refs[h])
        if complete:
            remaining = [h for h in range(36) if h not in by_time]
            group = 'orbitA' if chain in (6,4,1,3) else 'orbitB'
            for shard in range(4):
                baseline = old['orbits'][f'b08-orb03-{chain}-{shard}']
                assert baseline['exit']=='0' and baseline['account'].startswith('COMPLETED|4|')
                previous = read_receipt(baseline)
                new = extension[f'b08-{group}03-36-{chain}-{shard}']
                assert new['job'] not in jobs
                jobs.add(new['job'])
                expected = remaining[shard::4]
                if chain == 0 and shard in (1,2,3):
                    assert new['exit']=='124' and new['account']=='FAILED|7|5596'
                    assert new['job']=={1:6132294,2:6132293,3:6132292}[shard]
                    assert sha256(new['raw'].encode()).hexdigest()==new['sha']
                    measured = [json.loads(line) for line in new['raw'].splitlines()]
                    assert [r['origin'] for r in measured]==expected[:-1]
                    retry = extension[f'b08-lastplanes03-36-0-{expected[-1]}']
                    assert retry['exit']=='0' and retry['account'].startswith('COMPLETED|16|')
                    assert retry['job'] not in jobs
                    jobs.add(retry['job'])
                    final, = read_receipt(retry)
                    measured.append(final)
                else:
                    assert new['exit']=='0' and new['account'].startswith('COMPLETED|7|')
                    measured = read_receipt(new)
                assert [r['origin'] for r in measured] == expected
                for prior,r in zip(previous,measured,strict=True):
                    h = r['origin']
                    assert prior['origin']==h and prior['field_sha256']==r['field_sha256']==digest
                    assert h not in by_time
                    by_time[h] = read_planes(r['ward'],h,certified(prior['ward'],h,36,-1))
            assert set(by_time) == set(range(36))
        all_fields.append({k:mean([r[k] for r in by_time.values()]) for k in by_time[0]})
    assert len(pilot)==8 and len(jobs)==len(pilot)+len(extension)
    return all_fields


def check_quarter(fields):
    choices=((21,(0,1,0,-1)),(1,(0,3,1,-3)),(2,(1,3,1,-3)))
    coeff={}
    for weight, vector in choices:
        for k,c in square_coefficients(-1,vector).items():
            coeff[k]=coeff.get(k,0)+weight*c
    assert sum(map(abs,coeff.values()))==237
    # The largest defect bound over the original two fields and six price certificates.
    q=Fraction(1,30000)
    total=Fraction(6*36**4,80)*q**6/(1-q)
    deficit=max(Fraction(103,10**27),Fraction(41,10**26),total/(1-total))
    # Each divided source-plane entry has two spin columns with endpoint norms <=6.
    correction=2*2*36*105*deficit
    limits=[ceil((upper_endpoint(coeff,field)+correction)*10**12) for field in fields]
    assert max(limits)==-10446
    print('32 quarter-orbit reads; upper endpoints x 1e12',limits)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    check_quarter(field_means())
