"""Verify the complete negative-mass orbit and the matched-origin period-48 chains."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import log
import json

from check_heavy_ward_reflection import readings
from check_rhmc_ward_continued_fields import center_rows, certified
from check_ward_matched_large_clocks import (
    certified_planes, decimal_bounds, determinant, mean, mean_rows, packet_pins,
)
from check_ward_matched_parent_orbit import pinned, verify_reciprocity


def raw_rows(run):
    raw = run['raw'].encode()
    assert sha256(raw).hexdigest() == run['digest']
    return list(map(json.loads, raw.splitlines()))


def decode(records):
    direct, planes = {}, {}
    for row in records:
        origin = row['origin']
        assert origin not in direct
        direct[origin] = certified(row['ward'], origin, 48, -1)
        planes[origin] = certified_planes(row['ward'], F(-1,2592), range(-16,32))
        readings(planes[origin], direct[origin])
    return direct, planes


def lift_defect(scan, field, period_in_beta, q):
    assert scan['field_sha256'] == field and scan['period'] == 48
    assert scan['units'] == 65536 and scan['half_trace_error_per_face'] == '1/250'
    floors = scan['redistributed_floors']
    assert len(floors) == 16
    price = F(max(floors),65536)-F(1,250)
    assert (80/q)**1250 < period_in_beta**int(10000*price)
    tail = F(6*48**4,80)*q**6/(1-q)
    return tail/(1-tail)


def products(rows):
    return tuple(decimal_bounds(determinant(rows[k],rows[k+1]),10**18) for k in (1,0))


def empirical(rows, distinct):
    pairs = [(i,k) for i,k in product(range(len(rows)), repeat=2) if not distinct or i!=k]
    return tuple(decimal_bounds(mean([determinant(rows[i][col],rows[k][col+1])
                                     for i,k in pairs]),10**18) for col in (1,0))


def parent(matched):
    extra = pinned('ward_matched_parent_orbit48.json.xz',
                   '4c1e2130d3fccf99c93d2a74110fdf65a1c740bbf42b20eda8cce9dbdecbd62f')
    base = 'b08-queue04-48-3-minus'
    header, field, *initial = raw_rows(matched['runs'][base])
    digest = header['input_sha256']
    assert digest == field['sha256'] == 'fdc9cfcedaff8c1031218f75db23fcb6fed52cd47e15a8da42bbafe9c5dd27fa'
    assert field['accepted'] == 0
    assert [r['origin'] for r in initial] == list(range(0,48,6))
    records = list(initial)
    expected = [h for h in range(48) if h%6]
    primary_jobs = set()
    used = set()
    for i in range(10):
        primary = f'b08-fullparent04-48-minus-{i}'
        complement = f'b08-complement04-48-{i}'
        run = extra['runs'][primary]
        job, state, cpus, elapsed = run['account'].split('|')
        assert state == 'TIMEOUT' and cpus == '24' and int(elapsed)>0 and job not in primary_jobs
        assert run['exit'] == '143'
        primary_jobs.add(job)
        rows = raw_rows(run)
        plan = expected[i::10]
        assert [r['origin'] for r in rows] == plan[:len(rows)]
        records.extend(rows)
        run = extra['runs'][complement]
        assert run['account'] == extra['runs'][primary]['account']
        rows = raw_rows(run)
        assert [r['origin'] for r in rows] == ([plan[-1]] if run['exit']=='0' else [])
        assert run['exit'] in ('0','143')
        records.extend(rows)
        used.update((primary,complement))
    missing = sorted(set(range(48)) - {r['origin'] for r in records})
    assert missing == [26,28,32,38,40,44]
    for h in missing:
        name = f'b08-redo04-48-{h}'
        run = extra['runs'][name]
        job, state, cpus, elapsed = run['account'].split('|')
        assert state == 'COMPLETED' and cpus == '24' and int(elapsed)>0 and job not in primary_jobs
        assert run['exit']=='0'
        primary_jobs.add(job)
        rows = raw_rows(run)
        assert [r['origin'] for r in rows] == [h]
        records.extend(rows)
        used.add(name)
    assert set(extra['runs']) == used
    assert sorted(r['origin'] for r in records) == list(range(48))
    assert all(r['field_sha256']==digest for r in records)
    direct,planes = decode(records)
    verify_reciprocity(planes,48)
    scan = matched['lift_scans'][base]['result']
    defect = lift_defect(scan,digest,48,F(1,240000))
    expected_products = {6:((197655,197681),(-241574,-241505)), 1:((4006,4033),(-168301,-168246))}
    for stride in (6,1):
        row = center_rows(mean_rows([direct[h] for h in range(0,48,stride)]),defect)
        assert products(row) == expected_products[stride]
        print('parent 3, stride',stride, products(row))
    marks = [mean([p[0,-1,x,y][0] for p in planes.values()]) for x,y in product('EB',repeat=2)]
    full_spin = tuple(map(sum,zip(*marks,strict=True)))
    assert decimal_bounds(full_spin,10**10) == (-3119,-3117)
    volume = 48**4
    eta = F(1,2**49)
    price = F(max(scan['redistributed_floors']),65536) - F(1,250) - 4*eta
    q = F(1,240000)
    assert (80/q)**1250 < 48**int(10000*price)
    assert F(1,100)-F(1,2592)-8*eta > F(1,106)
    variation = 4*eta*(2*48*12*106+12**2*8*106**2)
    lift = 2*4*12**2*106*defect
    assert full_spin[1]+variation+lift < -F(1,5*10**6)
    assert scan['all_face_floor_sum'] == 1984045438193
    energy = 6 - F(scan['all_face_floor_sum'],volume*65536) + F(6,250) + 24*eta
    assert energy < F(1,3)
    assert 12*2**147 < 2**151 and 48**4 < 2**24 and 8*106 < 2**10
    assert 151*(3*volume+1)+8*volume+60*volume+23 == 2765684910
    print('complete orbit, negative spin in ten-billionths', decimal_bounds(full_spin,10**10))
    print('ordered endpoint reversal pairs',48*47*2*4)


def short(matched):
    packet = pinned('ward_short_trajectories48.json.xz',
                    '88ad91d809c136806692f2eb344e820a35b713a7974dae1f32ad70fb77a0af68')
    sampled = []
    expected = [((6808,6823),(-28511,-28490)),((-68288,-68251),(254923,255017)),
                ((-241622,-241592),(-691356,-691289))]
    for i,chain in enumerate((0,1,3)):
        run = packet['runs'][f'b08-short04-48-{chain}-minus']
        job, state, cpus, elapsed = run['account'].split('|')
        assert job.isdecimal() and state=='COMPLETED' and cpus=='48' and int(elapsed)>0
        assert run['exit'] == '0'
        header, child, move, scan, *records = raw_rows(run)
        prior = raw_rows(matched['runs'][f'b08-queue04-48-{chain}-minus'])
        seed = 4624800+chain
        assert header == dict(period=48,seed=seed,sign=-1,input_sha256=prior[0]['input_sha256'],steps=4,batches=1)
        assert child['steps']==4 and child['seed']==seed
        assert child['configuration'].endswith(f'b{4*log(36):.6f}m0.000386n4')
        decisions = move['decisions']
        assert len(decisions)==4 and all(d.endswith(('Configuration accepted.','Configuration rejected.')) for d in decisions)
        assert sum(d.endswith('Configuration accepted.') for d in decisions)==child['accepted']==(3,2,3)[i]
        assert move['parent_links']!=move['child_links'] and header['input_sha256']!=child['sha256']
        assert [r['origin'] for r in records]==[0,12,24,36]
        assert all(r['field_sha256']==child['sha256'] for r in records)
        assert max(scan['lift']['redistributed_floors'])==(47316,38533,34861)[i]
        defect = lift_defect(scan['lift'],child['sha256'],36,F(1,32000))
        direct,_ = decode(records)
        row = center_rows(mean_rows(list(direct.values())),defect)
        assert products(row) == expected[i]
        sampled.append(row)
        print('short chain',chain,'accepted',child['accepted'],'individual',products(row))
    assert empirical(sampled,True) == ((-10140,-10113),(-78158,-78097))
    assert empirical(sampled,False) == ((-40438,-40411),(-103766,-103705))
    print('short three-field distinct',empirical(sampled,True),'with replacement',empirical(sampled,False))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    archive = pinned('ward_matched_clocks48.json.xz',packet_pins[48])
    parent(archive)
    short(archive)
