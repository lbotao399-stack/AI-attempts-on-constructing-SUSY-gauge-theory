"""Replay complete physical time orbits and matched sea/valence continuations."""
from fractions import Fraction as F
from hashlib import sha256
import json
import lzma
from math import log
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from check_rhmc_ward_first_batches import mean_rows, read_rows
from check_rhmc_ward_matched_endpoints import aggregate, secant
from check_rhmc_ward_multiperiod import cross, decimal_bounds
from check_ward_thermal_calibration import check_common_energies, check_thermal_calibration


def read_receipt(record):
    assert record['account'].split('|')[0]=='COMPLETED'
    assert int(record['account'].split('|')[2])>0
    assert sha256(record['raw'].encode()).hexdigest()==record['sha']
    return list(map(json.loads,record['raw'].splitlines()))


def certified(raw, origin, n, sign):
    lines = [line.split() for line in raw.splitlines()]
    for tag,indices in [('solve',range(4)),('row',range(3))]:
        entries = [v for v in lines if v[0]==tag]
        assert [int(v[2]) for v in entries]==list(indices)
        assert all(float(v[1])==sign/2592 for v in entries)
    assert [(int(v[1]),int(v[2])) for v in lines if v[0]=='converted']==[(n,origin)]
    errors = [v for v in lines if v[0]=='cert_residual']
    assert [int(v[1]) for v in errors]==list(range(4))
    assert all(0<=float.fromhex(v[2])<1e-13 for v in errors)
    return read_rows(dict(ward=raw,origin=origin),n,F(1,100))


def center_rows(rows, defect):
    # Four spin terms and endpoint norm product at most 144.
    bound = 2*576*105*defect
    return [[(lo-bound,hi+bound) for lo,hi in channel] for channel in rows]


def placed(fields):
    return [decimal_bounds(x,s) for x,s in zip(aggregate(fields),(10**18,10**18,10**8),strict=True)]


def mix(rows, fraction):
    return [[tuple((1-fraction)*a+fraction*b for a,b in zip(x,y,strict=True))
             for x,y in zip(left,right,strict=True)] for left,right in zip(*rows,strict=True)]


def odds_root(coeff):
    """Enclose the simple zero for a positive cold and a negative hot coefficient."""
    assert coeff[0][0]>0 and coeff[2][1]<0
    def endpoint(side):
        lo,hi = 0,100000
        while hi-lo>1:
            num = (lo+hi)//2
            den = 100000-num
            test = den**2*coeff[0][side]+2*den*num*coeff[1][side]+num**2*coeff[2][side]
            if test>0:
                lo = num
            else:
                hi = num
        return (lo,hi)[side]
    return endpoint(0),endpoint(1)


def check_four_orbit_extrema(rows):
    def entry(i,j,k):
        return cross([rows[i],rows[j]])[0][k]
    sectors = ([(0,0),(0,2),(2,2)],[(0,1),(0,3),(2,1),(2,3)],[(1,1),(1,3),(3,3)])
    for sector in sectors:
        values = [entry(i,j,0) for i,j in sector]
        assert values[0][0]>max(v[1] for v in values[1:])
        assert values[-1][1]<min(v[0] for v in values[:-1])
        assert values[-1][1]<0
    for i in (0,2):
        assert entry(i,1,1)[0] > entry(i,3,1)[1]
    assert entry(1,1,1)[0] > entry(1,3,1)[1] and entry(1,3,1)[0] > entry(3,3,1)[1]
    # Cold quadratic is strictly concave. At h>=1/20 its derivative toward cold 2
    # at cold 0 is strictly negative with hot 1.
    assert entry(0,0,1)[1]+entry(2,2,1)[1]-2*entry(0,2,1)[0]<0
    assert 19*(entry(0,2,1)[1]-entry(0,0,1)[0])+entry(2,1,1)[1]-entry(0,1,1)[0]<0
    for i,j in ((0,1),(2,3),(0,3)):
        bounds=odds_root([entry(i,i,1),entry(i,j,1),entry(j,j,1)])
        print('Denominator hot-weight root x 100000 for chains',i,j,bounds)
    common=mean_rows(rows)
    # A simultaneous coordinate perturbation of 12/10^7 covers the same
    # perturbation to both stratum means at equal stratum weight.
    strata = [mean_rows(rows[0::2]), mean_rows(rows[1::2])]
    comparison = mix(strata, F(7,125))
    check_thermal_calibration(common, comparison)
    assert all(v[1]<0 for v in check_common_energies(
        comparison,[184,1316442410,18210719469,2033048466]))
    width=F(12,10**7)
    widened=[[(x-width,y+width) for x,y in channel] for channel in common]
    assert all(v[1]<0 for v in cross([widened,widened])[0])


def replay():
    data = json.loads(lzma.decompress((here/'rhmc_ward_continued_fields.json.xz').read_bytes()))
    centers = json.loads(lzma.decompress((here/'ward_temporal_center_fields.json.xz').read_bytes()))
    def digest_for(seed):
        return next(r['metadata']['field_sha256'] for r in centers if r['metadata']['seed']==seed)
    limits = {(36,0):(209969,F(103,10**27)),(36,1):(210225,F(41,10**26)),
              (42,0):(411505,F(303,10**28)),(42,3):(412273,F(34,10**32)),
              (48,0):(213041,F(574,10**32)),(48,1):(213297,F(13,10**33))}
    starts,fields = {},{}
    for name,record in data['starts'].items():
        n,chain = map(int,name.split('-')[-2:])
        header,*origins = read_receipt(record)
        digest = header['sha256']
        assert 'type = rhmc, mass = -0.000386,' in '\n'.join(header['diagnostics'])
        assert [r['origin'] for r in origins]==[0,n//4,n//2,3*n//4]
        assert all(r['sha256']==digest and r['configuration']==header['configuration'] for r in origins)
        if (n,chain) in limits:
            assert digest==digest_for(limits[n,chain][0])
        starts[n,chain] = digest
        fields[n,chain] = {r['origin']:certified(r['ward'],r['origin'],n,-1) for r in origins}

    slice_hash = sha256((here/'spatial_slice_certificate.hpp').read_bytes()).hexdigest()
    spatial_minima = (30978,30925)
    for c in (0,1):
        record = data['slices'][str(c)]
        assert record['job']==(6130860,6130861)[c] and record['account'].startswith('COMPLETED|8|')
        assert sha256(record['raw'].encode()).hexdigest()==record['sha']
        converted,side2,repeated,side3,hashes = record['raw'].splitlines()
        original = data['first_slices'][str(c)]
        assert original['job']==(6130727,6130726)[c] and original['account'].startswith('COMPLETED|8|')
        assert sha256(original['raw'].encode()).hexdigest()==original['sha']
        assert original['raw'].splitlines()[:4]==[converted,side2,repeated,side3]
        assert converted==repeated and converted.startswith('converted 36 0 ')
        assert hashes.split()==['digests',starts[36,c],slice_hash]
        for side,line in ((2,side2),(3,side3)):
            tag,tiling,scale,*values = line.split()
            assert (tag,int(tiling),int(scale))==('slice_floor',side,2**20)
            assert len(values)==36 and min(map(int,values))>2**20//100
            if side==3:
                assert min(map(int,values))==spatial_minima[c]
        rec = next(r for r in centers if r['metadata']['field_sha256']==starts[36,c])
        raw = json.loads(rec['raw'])
        action = 6-F(raw['all_face_floor_sum'],65536*36**4)
        # 14.33 < 4 log 36 < 14.34, certified by rational log series below.
        z = F(5,7)
        series = 16*sum(z**(2*j+1)/(2*j+1) for j in range(14))
        tail = 16*z**29/(29*(1-z*z))
        assert F(1433,100)<series<=series+tail<F(1434,100)
        assert (action-F(6,250))*series>F(421,100)
        assert (action+F(6,250))*(series+tail)<F(495,100)
    print('All 72 spatial slices and both scaled minimum actions passed.')

    for n,chains in [(36,(0,1)),(42,(0,3)),(48,(0,1))]:
        base = [center_rows(mean_rows(list(fields[n,c].values())),limits[n,c][1]) for c in chains]
        print('Starting four origins and all lifts',n,placed(base))

    original_jobs = {r['job'] for key,r in data['orbits'].items() if int(key.split('-')[-2])<2}
    assert original_jobs==set(range(6129936,6129944))
    assert len({r['job'] for r in data['orbits'].values()})==len(data['orbits'])
    defects = {c:limits[36,c][1] for c in (0,1)}
    assert set(data['center_prices']) == set(map(str,range(2,8)))
    for key,record in data['center_prices'].items():
        c = int(key)
        [scan] = read_receipt(record)
        assert scan['period']==36 and scan['units']==65536 and scan['half_trace_error_per_face']=='1/250'
        assert scan['field_sha256']==starts[36,c] and len(scan['redistributed_floors'])==16
        price = F(max(scan['redistributed_floors']),65536)-F(1,250)
        q = F(1,30000)
        assert (80/q)**1250 < 36**int(10000*price)
        total = F(6*36**4,80)*q**6/(1-q)
        assert 0<total<1
        defects[c] = total/(1-total)
    assert len({r['job'] for r in data['center_prices'].values()})==6
    for name,record in data['orbits'].items():
        chain,shard = map(int,name.split('-')[-2:])
        entries = read_receipt(record)
        assert record['exit']=='0' and record['account'].split('|')[1]=='4'
        assert [r['origin'] for r in entries]==[h for h in range(36) if h%9][shard::4]
        for r in entries:
            h = r['origin']
            assert h not in fields[36,chain] and r['field_sha256']==starts[36,chain]
            fields[36,chain][h] = certified(r['ward'],h,36,-1)

    full,cosets = [],[]
    for c in (0,1):
        by_time = fields[36,c]
        assert set(by_time)==set(range(36))
        prob = limits[36,c][1]
        full.append(center_rows(mean_rows(list(by_time.values())),prob))
        cosets.append([center_rows(mean_rows([by_time[h] for h in range(i,36,9)]),prob) for i in range(9)])
    combinations = [cross([x,y])[0] for x in cosets[0] for y in cosets[1]]
    assert [(sum(d[i][0]>0 for d in combinations),sum(d[i][1]<0 for d in combinations))
            for i in (0,1)]==[(45,36),(39,42)]
    print('All origins and lifts (cold/cold, cold/hot, hot/hot)')
    for i,j in ((0,0),(0,1),(1,1)):
        print(i,j,placed([full[i],full[j]]))
    for q in (0,1):
        def at(h):
            rows = mix(full,F(h,100000))
            return cross([rows,rows])[0][q]
        # The positive cold/cold and negative hot/hot coefficients force
        # one positive root in the odds h/(1-h), even for interval data.
        assert at(0)[0]>0 and at(100000)[1]<0
        def last_positive_test(index):
            lo,hi = 0,100000
            while hi-lo>1:
                mid = (lo+hi)//2
                if at(mid)[index]>0:
                    lo = mid
                else:
                    hi = mid
            return lo
        left,right = last_positive_test(0),last_positive_test(1)+1
        assert at(left)[0]>0 and at(right)[1]<0
        assert (left,right)==((15357,15359),(18590,18593))[q]
        # Enclose the other determinant on the entire root interval.
        other = 1-q
        h,k = F(left,100000),F(right,100000)
        coeff = [cross([full[i],full[j]])[0][other] for i,j in ((0,0),(0,1),(1,1))]
        weights = [((1-k)**2,(1-h)**2),(2*h*(1-h),2*k*(1-k)),(h*h,k*k)]
        bounds = [[a*b for a in v for b in w] for v,w in zip(coeff,weights,strict=True)]
        low,high = sum(map(min,bounds)),sum(map(max,bounds))
        assert (low>0 if q==0 else high<0)
        print('Other determinant throughout bracket / 1e18',decimal_bounds((low,high),10**18))
        print('Mixture zero in hot fractions / 100000',q,left,right)

    # Each mean includes every temporal origin and the Wilson-weighted fundamental lifts.
    complete = sorted(c for n,c in fields if n==36 and set(fields[n,c])==set(range(36)))
    assert complete==list(range(len(complete))) and len(complete)>=4
    rows = [center_rows(mean_rows(list(fields[36,c].values())),defects[c]) for c in complete]
    for length in range(2,len(complete)+1,2):
        pool = rows[:length]
        # Independent draws with replacement for a finite equal-weight physical-source law.
        common = mean_rows(pool)
        result = placed([common,common])
        if length==4:
            assert result[:2]==[(-10648917,-10648719),(-27060909,-27060450)]
        print('Complete bank, independent draws, period 36:',length,result)
        cold,hot = mean_rows(pool[0::2]),mean_rows(pool[1::2])
        for q,name in enumerate(('P','delta')):
            coeff = [cross([x,y])[0][q] for x,y in ((cold,cold),(cold,hot),(hot,hot))]
            print('Cold/cold, cold/hot, hot/hot coefficients x 1e18:',length,name,
                  [decimal_bounds(z,10**18) for z in coeff])
            if coeff[0][0]>0 and coeff[2][1]<0:
                bracket = odds_root(coeff)
                if length==4:
                    assert bracket==((4796,4798),(5454,5455))[q]
                print('Enclosed hot-weight root x 100000:',length,name,bracket)
    if len(rows) >= 6:
        cold,hot = mean_rows(rows[:6:2]),mean_rows(rows[1:6:2])
        # The mass-spin norm fixes the allowed side of the affine boundary.
        cold_upper = cold[0][1][1]-cold[0][0][0]
        hot_upper = hot[0][1][1]-hot[0][0][0]
        assert cold_upper*10**12 <= 421389 and hot_upper*10**12 <= -5482353
        assert 13*cold_upper+hot_upper < 0 and hot_upper < cold_upper
        for index,floor in enumerate((87916,348981)):
            left,mixed,right = [cross([x,y])[0][index] for x,y in
                                ((cold,cold),(cold,hot),(hot,hot))]
            assert left[1]-2*mixed[0]+right[1] < 0
            at_cut = (169*left[0]+26*mixed[0]+right[0])/196
            assert min(left[0],at_cut)*10**18 >= floor
        reference = mix([cold,hot],F(7,125))
        assert [decimal_bounds(v,10**18) for v in cross([reference,reference])[0]] == [
            (177590,177624), (475393,475479)]
        assert all(v[0]>0 for v in check_common_energies(
            reference,[10094,3362751534,27282872073,626199633]))
        print('Six fields: positive numerator and denominator whenever the mass spin cone holds.')
    check_four_orbit_extrema(rows[:4])
    from check_ward_thermal_weight_floor import check_weight_floor
    check_weight_floor(rows)
    all_four = [center_rows(mean_rows([fields[36,c][h] for h in (0,9,18,27)]),defects[c]) for c in range(8)]
    mean_four = mean_rows(all_four)
    print('Eight starts, four origins, independent draws:', placed([mean_four,mean_four]))

    hashes = {'relaxrun03.py':'7a767c49841e01ba9648fd86cad21fedb2cdfa53d55a95d32ab490f5809b0c38',
              'relaxworker03.py':'dce849612675d5e250198aea60a9bbe5bc9a6a31fa3956565ca76fd6991ff361'}
    assert {k:sha256(v['source'].encode()).hexdigest() for k,v in data['drivers'].items()}==hashes
    banks = {}
    jobs,outputs = set(),set()
    for name,record in sorted(data['runs'].items()):
        _,_,n,c,side,steps,batches = name.split('-')
        n,c,steps,batches = map(int,(n,c,steps,batches))
        assert side in ('minus','plus')
        sign = -1 if side=='minus' else 1
        header,*batch = read_receipt(record)
        assert header==dict(period=n,seed=3000001+1000*n+100*c,sign=sign,input_sha256=starts[n,c],
                            steps=steps,batches=batches)
        assert len(batch)==batches and record['job'] not in jobs
        jobs.add(record['job'])
        template = data['templates'][str(n)]
        mass = format(-1/2592,'.17g')
        assert template.count(mass)==3
        vals = [v.strip() for v in template.replace(mass,format(sign/2592,'.17g')).splitlines()]
        assert all(x+' = '+format(sign/2592,'.17g') in vals for x in ('mass','mes:mass','eva:mass'))
        assert all(v in vals for v in ('n = 1','d = 4','tlen = 0.12',f'beta = {4*log(n):.17g}'))
        for j,row in enumerate(batch):
            assert row['batch']==j and 0<=row['accepted']<=steps and len(row['plaquette'])==steps
            assert row['configuration'].endswith(f'm{-sign/2592:.6f}n{(j+1)*steps}')
            assert row['sha256'] not in outputs and row['sha256']!=starts[n,c]
            outputs.add(row['sha256'])
            origins = list(map(int,row['ward']))
            assert origins==[0,n//4,n//2,3*n//4]
            solved = [certified(raw,h,n,sign) for h,raw in zip(origins,row['ward'].values(),strict=True)]
            banks[n,c,sign,j] = (mean_rows(solved),solved[0],row['accepted'])
    for n in (36,42,48):
        chains = sorted({c for k,c,s,j in banks if k==n and (n,c,-1,0) in banks and (n,c,1,0) in banks})
        if len(chains)<2:
            continue
        prefixes = [chains] if len(chains)==2 else [[0,3] if n==42 else [0,1],chains]
        for selected in prefixes:
            for count in range(1,1+min(sum((n,c,s,j) in banks for j in range(2)) for c in selected for s in (-1,1))):
                for mode in (0,1):
                    sides = [[mean_rows([banks[n,c,s,j][mode] for j in range(count)]) for c in selected] for s in (-1,1)]
                    pair = [aggregate(side) for side in sides]
                    result = decimal_bounds(secant(pair[0][2],pair[1][2]),10**5)
                    deleted = []
                    if len(selected)>2:
                        for i in range(len(selected)):
                            reduced = [aggregate(side[:i]+side[i+1:])[2] for side in sides]
                            deleted.append(decimal_bounds(secant(*reduced),10**5))
                    if (n,selected,mode)==(42,[0,3],0):
                        assert result==(-208061,-53726)
                    if (n,selected,mode)==(42,[0,3],1):
                        assert result==(29728,38821)
                    print('Matched',n,selected,count,'four' if mode==0 else 'zero',
                          'accepted',[sum(banks[n,c,s,j][2] for c in selected for j in range(count)) for s in (-1,1)],
                          'secant / 100000',result,'delete one',deleted)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    replay()
