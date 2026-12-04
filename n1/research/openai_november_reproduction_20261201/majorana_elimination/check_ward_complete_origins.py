"""Reconstruct each temporal origin on two matched finite-cutoff Wilson fields."""
from fractions import Fraction
from itertools import product
from hashlib import sha256
import json
import lzma
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from check_rhmc_ward_continued_fields import certified, center_rows, read_receipt, mix
from check_rhmc_ward_first_batches import mean_rows
from check_rhmc_ward_multiperiod import cross, decimal_bounds
from check_winding_origins import add, difference
from check_ward_thermal_weight_floor import spin_data
from check_ward_thermal_calibration import midpoint_weight_bounds

def load(name):
    return json.loads(lzma.decompress((here/name).read_bytes()))


def field_orbits(period, chains, shards, cpus, source):
    starts = load('rhmc_ward_continued_fields.json.xz')['starts']
    center = load('ward_temporal_center_fields.json.xz')
    full = load(f'ward_complete_origins{period}.json.xz')
    by_chain = {}
    jobs = set()
    for chain,seed,defect in chains:
        header,*four = read_receipt(starts[f'b08-abs02-{period}-{chain}'])
        initial_origins = [0,period//4,period//2,3*period//4]
        assert [r['origin'] for r in four] == initial_origins
        digest = header['sha256']
        assert digest == next(v['metadata']['field_sha256'] for v in center if v['metadata']['seed']==seed)
        assert all(row['sha256']==digest for row in four)
        fields = {row['origin']:certified(row['ward'],row['origin'],period,-1) for row in four}
        rest = [h for h in range(period) if h not in initial_origins]
        for shard in range(shards):
            receipt = full[f'b08-{source}03-{period}-{chain}-{shard}']
            assert receipt['job'] not in jobs
            jobs.add(receipt['job'])
            assert receipt['account'].split('|')[1]==str(cpus)
            if (period,source,chain,shard) == (48,'recover',0,0):
                assert receipt['job']==6132045 and receipt['exit']=='124'
                assert receipt['account']=='FAILED|10|5882'
                assert sha256(receipt['raw'].encode()).hexdigest()==receipt['sha']=='9ef00d6a05d10affa13808fc59f9995456f624036dbcde3d824f5983536e04a7'
                values=[json.loads(line) for line in receipt['raw'].splitlines()]
                assert [r['origin'] for r in values] == [1,7,14,20,27,33,40]
                last=full['b08-last4803-48-0-46']
                assert last['job'] not in jobs and last['exit']=='0' and last['account'].startswith('COMPLETED|12|')
                jobs.add(last['job'])
                final, = read_receipt(last)
                assert final['origin']==46
                values.append(final)
            else:
                assert receipt['exit']=='0'
                values = read_receipt(receipt)
            assert [r['origin'] for r in values] == rest[shard::shards]
            for row in values:
                h = row['origin']
                assert row['field_sha256']==digest and h not in fields
                fields[h]=certified(row['ward'],h,period,-1)
        assert sorted(fields)==list(range(period))
        by_chain[chain] = digest,defect,fields
    assert len(jobs)==len(full)==shards*len(chains)+int((period,source)==(48,'recover'))
    return by_chain


def complete(period, chains, shards, cpus, source):
    fields = field_orbits(period,chains,shards,cpus,source)
    quarter = (0,period//4,period//2,3*period//4)
    endpoints,initial = [],[]
    for digest,defect,by_time in fields.values():
        endpoints.append(center_rows(mean_rows(list(by_time.values())),defect))
        initial.append(center_rows(mean_rows([by_time[h] for h in quarter]),defect))
    return endpoints,initial


def coefficients(rows, mark):
    return [cross([rows[i],rows[j]])[0][mark] for i,j in ((0,0),(0,1),(1,1))]


def inspect(period, rows):
    for index,label in enumerate(('P','delta')):
        boxes=coefficients(rows,index)
        print(period,label,[decimal_bounds(v,10**18) for v in boxes])
    for field in rows:
        scalar,temporal=field[0]
        print(period,'twice spin norms', [decimal_bounds(v,10**12) for v in (add(temporal,scalar),difference(temporal,scalar))])


def check_thermal_range(rows, power, inside, outside, tangent):
    def corner_box(weight):
        return product(*(entry for channel in mix(rows,weight) for entry in channel))

    def tangent_upper(weight):
        slope = (tangent+1/tangent)/(2*power)
        f = (tangent-1/tangent)/2
        return max(-dv+slope*tangent**-power*p+(f-slope)*v
                   for p,v,dp,dv in map(spin_data,corner_box(weight)))

    for weight in (Fraction(0), Fraction(inside,100000)):
        for p,v,dp,dv in map(spin_data,corner_box(weight)):
            assert p>0 and v>0
            lo,hi = Fraction(0),Fraction(16)
            assert hi**power*v>p
            for _ in range(36):
                mid=(lo+hi)/2
                if mid**power*v>p:hi=mid
                else:lo=mid
            assert lo>0 and -dp>p*(hi-1/hi)/2 and dv<v*(lo-1/lo)/2
    assert all(tangent_upper(t)<0 for t in (Fraction(outside,100000),Fraction(1)))
    return tangent_upper


def check_roots(rows,power,expected,inside,outside,tangent):
    bounds = expected
    for index,(lo,hi) in enumerate(bounds):
        cold,mixed,hot=coefficients(rows,index)
        assert cold[0]>0 and hot[1]<0
        left=mix(rows,Fraction(lo,100000))
        right=mix(rows,Fraction(hi,100000))
        assert cross([left,left])[0][index][0]>0 and cross([right,right])[0][index][1]<0
    assert bounds[0][1]<bounds[1][0]
    left,right = [mix(rows,Fraction(h,100000)) for h in bounds[0]]
    denominators = [cross([a,b])[0][1] for a,b in ((left,left),(left,right),(right,right))]
    assert min(lo for lo,hi in denominators)>0
    tangent_upper=check_thermal_range(rows,power,inside,outside,tangent)
    assert all(tangent_upper(Fraction(h,100000))<0 for h in bounds[0])
    for i in (0,1):
        a,b,c = coefficients(rows,i)
        assert a[1]-2*b[0]+c[1]<0
        cut=mix(rows,Fraction(outside,100000))
        assert min(a[0],cross([cut,cut])[0][i][0])>0
    print("roots x 100000",bounds,"other determinant at numerator zero x 1e18",
          decimal_bounds((min(v[0] for v in denominators),max(v[1] for v in denominators)),10**18))



def check_period48():
    fields = [(0,213041,Fraction(574,10**32)), (1,213297,Fraction(13,10**33))]
    rows, pilot = complete(48,fields,6,10,'recover')
    scale = 10**18
    def at(bank, h):
        row = mix(bank, Fraction(h,100000))
        return cross([row,row])[0]
    # The numerator in positive odds has signs (-,-,+), hence a unique positive zero.
    assert [decimal_bounds(v,scale) for v in coefficients(rows,0)] == [
        (-2330,-2322),(-57378,-57355),(425060,425097)]
    assert at(rows,22408)[0][1]<0<at(rows,22415)[0][0]
    for a,b in ((1851,1912),(3154,3215)):
        before, after = at(rows,a)[1], at(rows,b)[1]
        assert (before[0]>0 and after[1]<0) or (before[1]<0 and after[0]>0)
    left,right = [mix(rows,Fraction(h,100000)) for h in (22408,22415)]
    denominators = [cross([u,v])[0][1] for u,v in ((left,left),(left,right),(right,right))]
    assert decimal_bounds((min(v[0] for v in denominators),max(v[1] for v in denominators)),scale)==(71611,71683)

    width = Fraction(1,10**8)
    widened = [[[(lo-width,hi+width) for lo,hi in channel] for channel in field] for field in rows]
    left,right = [mix(widened,h) for h in (Fraction(19,100),Fraction(13,50))]
    pairs = [(left,left),(left,right),(right,right)]
    assert [decimal_bounds(cross([u,v])[0][0],scale) for u,v in pairs] == [
        (-6930,-746),(-4152,3067),(1259,9515)]
    assert [decimal_bounds(cross([u,v])[0][1],scale) for u,v in pairs] == [
        (40745,57939),(60652,79676),(89453,110307)]
    support = (Fraction(1,5),Fraction(49,50),Fraction(101,100),Fraction(50))
    floors = [[a for a,b in midpoint_weight_bounds(box,support,8,10**24)] for box in (left,right)]
    assert floors == [[2410015471,131029887401380098,98800305731173260,195],
                      [48172152582,11795181743960208,293386032091293959,265]]

    # The negative-spin tangent is affine in the six readings and in the pilot weight.
    assert at(pilot,89333)[0][1]<0<at(pilot,89323)[0][0]
    x = Fraction(129,125)
    derivative = (x+1/x)/32
    for h in (89323,89333):
        box = mix(pilot,Fraction(h,100000))
        for point in product(*(v for row in box for v in row)):
            plus,minus,_,dminus = spin_data(point)
            assert -dminus+derivative*x**-16*plus+((x-1/x)/2-derivative)*minus<0
    print('48 origins on both fields: regular six-reading zero; four fixed positive energy-node weights',floors)


def main():
    rows,initial = complete(42,[(0,411505,Fraction(303,10**28)),(3,412273,Fraction(34,10**32))],8,6,'therm')
    inspect(42,rows)
    padded=[[[ (lo-Fraction(1,10**8),hi+Fraction(1,10**8)) for lo,hi in channel]
             for channel in field] for field in rows]
    a=Fraction(10813,10000)
    derivative=(a+1/a)/28
    cut=mix(padded,Fraction(16040,100000))
    for field in (cut,padded[1]):
        for point in product(*(v for row in field for v in row)):
            plus,minus,dplus,dminus=spin_data(point)
            assert -dminus+derivative*a**-14*plus+((a-1/a)/2-derivative)*minus<0
    for index,floor in enumerate((1166,26323)):
        assert min(cross([u,v])[0][index][0]*10**18 for u,v in
                   ((padded[0],padded[0]),(padded[0],cut),(cut,cut))) >= floor

    check_roots(rows,14,[(18785,18791),(24779,24785)],12683,12691,Fraction(10813,10000))
    print('four origins')
    inspect(42,initial)
    check_roots(initial,14,[(16049,16052),(25196,25198)],13973,13980,Fraction(612,625))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    main()
    check_period48()
