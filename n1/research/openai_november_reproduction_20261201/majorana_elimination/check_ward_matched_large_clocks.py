"""Replay the short and physical clock tests on matched larger-period descendants."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import isqrt
from pathlib import Path
import argparse
import json
import lzma
import struct

from sympy import Matrix

from check_heavy_ward_reflection import readings
from check_rhmc_ward_continued_fields import center_rows, certified, read_receipt
from check_rhmc_ward_first_batches import mean, mean_rows
from check_rhmc_ward_multiperiod import decimal_bounds
from check_ward_scalar_clock_orbits import full_spin_rows, ordered_wronskians
from check_ward_thermal_planes import certified_planes, load
from check_winding_origins import determinant, difference, half, times

here = Path(__file__).resolve().parent
packet_pins = {
    42: '186e4cc7780cc1e0003948a3e0dd14e8e65f0d9c00389c9f96b88c37c2b9137b',
    48: '3c84a6dcb7c42445b7e6e608c25336ba0de9a762d7b2c98d1f494c81c09d47f0',
}


def matched_fields(period, archive, sign):
    starts = load('rhmc_ward_continued_fields.json.xz')['starts']
    target = period // 3
    shifts = range(-target, period-target)
    chains, cores, stride, stem = {42: ((0,2,3),32,7,'match'), 48: ((0,1,3),48,6,'queue')}[period]
    plane_fields, direct_fields, accepted, field_ids = [], [], [], []
    for chain in chains:
        name = f'b08-{stem}04-{period}-{chain}-' + ('minus' if sign < 0 else 'plus')
        rec = archive['runs'][name]
        job, state, allocated, seconds = rec['account'].split('|')
        assert job.isdecimal() and state == 'COMPLETED' and allocated == str(cores) and int(seconds)>0
        assert rec['exit']=='0' and sha256(rec['raw'].encode()).hexdigest()==rec['digest']
        head, field, *records = map(json.loads,rec['raw'].splitlines())
        initial, *_ = read_receipt(starts[f'b08-abs02-{period}-{chain}'])
        assert head == dict(period=period, steps=7, batches=1, sign=sign,
                            seed=4100000+period*100+chain, input_sha256=initial['sha256'])
        assert field['steps']==7 and field['seed']==head['seed'] and 0<=field['accepted']<=7
        assert field['configuration'].endswith(f'm{-sign/2592:.6f}n7')
        assert [r['origin'] for r in records] == list(range(0,period,stride))
        field_ids.append(field['sha256'])
        accepted.append(field['accepted'])
        origins, direct = [], []
        for rec in records:
            assert rec['field_sha256']==field['sha256']
            ward = rec['ward']
            direct.append(certified(ward,rec['origin'],period,sign))
            plane = certified_planes(ward,F(sign,2592),shifts)
            readings(plane,direct[-1])
            origins.append(plane)
        plane_fields.append({k:mean([row[k][0] for row in origins]) for k in origins[0]})
        direct_fields.append(mean_rows(direct))
    assert len(set(field_ids))==len(chains)
    return plane_fields, direct_fields, accepted, field_ids


def panel(planes, direct, period, distinct):
    target = period//3
    clocks = range(4, target+2)
    pairs = [(i,k) for i,k in product(range(len(direct)),repeat=2) if not distinct or i!=k]
    ordered = ordered_wronskians(planes,clocks,F(0),target=target)
    w = {j:mean([ordered[i,k,j] for i,k in pairs]) for j in clocks}
    u = {j:(lo/(period//2-j),hi/(period//2-j)) for j,(lo,hi) in w.items()}
    ratio = None
    if u[4][0]>0 and u[5][0]>0:
        ratio = decimal_bounds((u[5][0]/u[4][1],u[5][1]/u[4][0]),10**6)
    top = mean([determinant(direct[i][1],direct[k][2]) for i,k in pairs])
    bottom = mean([determinant(direct[i][0],direct[k][1]) for i,k in pairs])
    log_convex = difference(times(u[target-1],u[target+1]),times(u[target],u[target]))
    return dict(
        short=decimal_bounds(w[4],10**18),
        ratio=ratio,
        triple=[decimal_bounds(w[j],10**18) for j in (target-1,target,target+1)],
        log_convex=decimal_bounds(log_convex,10**36),
        numerator=decimal_bounds(top,10**18),
        denominator=decimal_bounds(bottom,10**18),
    )


def positive_clock_separator(planes, period, clocks, weights):
    ordered = ordered_wronskians(planes, clocks, F(0), target=period//3)
    prices = []
    for i,k in combinations_with_replacement(range(len(planes)),2):
        terms = [mean([ordered[i,k,j],ordered[k,i,j]]) for j in clocks]
        prices.append(tuple(sum(w*edge for w,edge in zip(weights,column,strict=True))/sum(weights)
                            for column in zip(*terms,strict=True)))
    return max(hi for lo,hi in prices)


def signed_product_clock_bound(planes, clocks=(7, 16, 17, 18, 19, 20),
                               weights=(1, 33954, 54792, 70908, 176995, 315989),
                               target=14, scale=(1, 1, 1)):
    """Enclose a symmetric clock form and its response to single-history row errors."""
    normalization = sum(map(abs, weights))
    ordered = ordered_wronskians(planes, clocks, F(0), target=target)
    entries = {}
    for i, k in combinations_with_replacement(range(len(planes)), 2):
        marks = [mean([ordered[i, k, j], ordered[k, i, j]]) for j in clocks]
        entries[i, k] = entries[k, i] = tuple(
            sum(w * mark[end if w >= 0 else 1-end]
                for w, mark in zip(weights, marks, strict=True)) / normalization
            for end in (0, 1)
        )
    upper = [
        entries[i, i][1] + sum(F(scale[k], scale[i]) * max(map(abs, entries[i, k]))
                               for k in range(len(planes)) if i != k)
        for i in range(len(planes))
    ]
    full = full_spin_rows(planes, clocks, F(0), target)
    linear_cost = F(0)
    for j, weight in zip(clocks, weights, strict=True):
        for spin in (-1, 1):
            values = [full[i, j, spin] for i in range(len(planes))]
            slopes = [half(difference(full[i, j+1, spin], full[i, j-1, spin]))
                      for i in range(len(planes))]
            for row in (values, slopes):
                squared = sum(max(map(abs, bounds))**2 for bounds in row)
                scaled = squared * 10**40
                norm_upper = F(isqrt(scaled.numerator // scaled.denominator) + 1, 10**20)
                assert norm_upper**2 >= squared
                linear_cost += 2 * abs(weight) * norm_upper / normalization
    return upper, linear_cost


def reflection_error(planes, period, clocks):
    """Lower bound on the largest error in the six original spin readings."""
    reflected = [period-j for j in clocks]
    full = full_spin_rows(planes, list(clocks)+reflected, F(0), target=period//3)
    box = [[difference(full[i,j,1],full[i,period-j,-1]) for j in clocks]
           for i in range(len(planes))]
    center = Matrix([[10**6*(lo+hi)/2 for lo,hi in row] for row in box])
    radius = Matrix([[10**6*(hi-lo)/2 for lo,hi in row] for row in box])
    inverse = center.inv()
    price = inverse * Matrix.ones(len(planes), 1)
    perturbation = inverse.applyfunc(abs)*radius
    norm = max(sum(perturbation.col(i)) for i in range(len(clocks)))
    assert norm < 1
    if period == 48 and clocks == (3,4,45):
        assert norm < F(1,40000) and sum(map(abs,price)) < F(69,250)
    return (1-norm)/(2*10**6*sum(map(abs,price)))


def include_period48_lifts(archive, sign, planes, direct):
    """Charge the Wilson-weighted fundamental lifts of each measured adjoint field."""
    scanner = archive['sources']['price03.py'].encode()
    q = F(1, 240000)
    tail = F(6*48**4, 80)*q**6/(1-q)
    defect = tail/(1-tail)
    allowance = 4*36*105*defect
    for i, chain in enumerate((0, 1, 3)):
        name = f'b08-queue04-48-{chain}-' + ('minus' if sign < 0 else 'plus')
        job = archive['runs'][name]
        field = json.loads(job['raw'].splitlines()[1])
        scan = archive['lift_scans'][name]
        assert scan['code'] == 0 and scan['allocation'] == job['account'].split('|')[0]
        assert scan['field'] == field and field['accepted'] == 0
        assert scan['scanner_sha256'] == sha256(scanner).hexdigest()
        data = scan['result']
        assert data['field_sha256'] == field['sha256'] and data['period'] == 48
        assert data['units'] == 65536 and data['half_trace_error_per_face'] == '1/250'
        floors = data['redistributed_floors']
        assert len(floors) == 16 and max(floors) == (48630, 40011, 35973)[i]
        price = F(max(floors), 65536) - F(1, 250)
        assert (80/q)**1250 < 48**int(10000*price)
        planes[i] = {k: (lo-allowance, hi+allowance) for k, (lo, hi) in planes[i].items()}
        direct[i] = center_rows(direct[i], defect)
    assert allowance < F(32, 10**24)


def parent_link_replay(path, archive):
    records = []
    for sign in ('minus','plus'):
        lines = list(map(json.loads, archive['runs'][f'b08-match04-42-0-{sign}']['raw'].splitlines()))
        checksums = {r['ward'].splitlines()[0].split()[4] for r in lines[2:]}
        assert lines[1]['accepted']==0 and len(checksums)==1
        records.append((lines[0]['input_sha256'], lines[1]['sha256'], struct.pack('>d',float(checksums.pop()))))
    assert records[0]==records[1]
    parent, child, new_checksum = records[0]
    assert path.stat().st_size==28+128*42**4
    links = sha256()
    with path.open('rb') as source:
        header = source.read(28)
        assert struct.unpack('>5I',header[:20])==(2,42,42,42,42)
        before, after = sha256(header), sha256(header[:20]+new_checksum)
        for block in iter(lambda:source.read(1<<20),b''):
            before.update(block)
            after.update(block)
            links.update(block)
    assert (before.hexdigest(),after.hexdigest())==(parent,child)
    assert links.hexdigest()=='da431120dd52ffcd148dd72c05c530d43a6cc467370c2abe37678f9a160f73e2'


def replay(period):
    path = here/f'ward_matched_clocks{period}.json.xz'
    packed = path.read_bytes()
    assert sha256(packed).hexdigest()==packet_pins[period]
    archive=json.loads(lzma.decompress(packed))
    assert len(archive['runs'])==6
    assert len({r['account'].split('|')[0] for r in archive['runs'].values()})==6
    for sign in (-1,1):
        planes,direct,accepted,fields = matched_fields(period,archive,sign)
        if period == 48:
            include_period48_lifts(archive, sign, planes, direct)
            for clocks, floor in (((3,4,45), F(181,10**8)), ((31,32,33), F(54,10**9))):
                lower = reflection_error(planes, period, clocks)
                assert lower > floor
                print(period, sign, clocks, 'one-history error floor in trillionths', int(lower*10**12))
            bound = positive_clock_separator(planes, period, (8, 15), (1, 30000))
            assert bound*10**18 < (-5873 if sign < 0 else -5743)
            upper, linear = signed_product_clock_bound(
                planes, (15,16,17,18,21,22,23), (1,-3,3,-1,48,-96,48), 16, (50,25,7))
            print(period, sign, 'difference test, scaled row bounds',
                  [decimal_bounds((v, v), 10**18) for v in upper])
            assert max(upper) < -F(860, 10**18) and linear < F(936, 10**9)
            q = F(9, 10**10)
            assert linear*q + 4*q*q < F(860, 10**18) and q*q > 3*F(5, 10**10)**2
        if period == 42:
            bound = positive_clock_separator(planes, period, (7,17,19), (1,2**16,2**19))
            assert bound*10**18 < (-15450 if sign<0 else -15364)
            print(period, sign, 'largest normalized positive-clock test', decimal_bounds((bound,bound),10**18))
            bounds, linear_cost = signed_product_clock_bound(planes)
            assert all(value * 10**18 < -1414 for value in bounds)
            print(period, sign, 'six-clock signed product upper endpoints',
                  [decimal_bounds((v, v), 10**18) for v in bounds])
            assert linear_cost < F(3974 if sign < 0 else 3930, 10**9)
            q = F(7, 2 * 10**10)
            assert linear_cost*q + 4*q*q < F(1414, 10**18) and q*q > 3*F(2, 10**10)**2
        for distinct in (True,False):
            data = panel(planes,direct,period,distinct)
            if period == 42:
                assert accepted == [0,4,4] and data['denominator'][0]>0
                if distinct:
                    assert data['ratio'][0]>100000 and data['log_convex'][0]>0
                    assert data['numerator'][0]>0 and min(a for a,b in data['triple'])>0
                else:
                    assert data['short'][1]<0 and data['numerator'][1]<0
                    assert data['triple'][2][0]>data['triple'][1][1]
            if period == 48:
                assert accepted == [0,0,0] and data['short'][1] < 0
                assert data['numerator'][0] > 0 and data['denominator'][0] > 0
            print(period, sign, accepted, 'distinct' if distinct else 'with replacement', data)
    return archive


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--parent42',type=Path,help='also replay the byte-level link comparison on parent 0')
    args = parser.parse_args()
    for period in packet_pins:
        archive = replay(period)
        if period==42 and args.parent42:
            parent_link_replay(args.parent42,archive)
