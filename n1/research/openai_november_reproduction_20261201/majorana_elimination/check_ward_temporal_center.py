"""Exact center-character and native spin-trace checks for separated Ward readings."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json
import lzma
from math import ceil, floor, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_ward_flux_orientation import reader, row_at


def characters():
    # Each entry is exp(2 h). Unit odds also test vanishing tanh h.
    for odds in ((F(1),)*4, (F(2,3),F(3),F(1,5),F(7,4)),
                 (F(2),F(1),F(3,5),F(1),F(4,7))):
        spins = [(z,prod(o for o,s in zip(odds,z) if s==1))
                 for z in product((-1,1),repeat=len(odds)) if prod(z)==1]
        norm = sum(w for _,w in spins)
        u = [(o-1)/(o+1) for o in odds]
        for size in range(len(odds)+1):
            for marked in combinations(range(len(odds)),size):
                direct = sum(w*prod(z[i] for i in marked) for z,w in spins)/norm
                formula = (prod(u[i] for i in marked)
                           +prod(x for i,x in enumerate(u) if i not in marked))/(1+prod(u))
                assert direct == formula
    print('All marked even-parity character sums match explicit Wilson weights.')


def pulses(n, offset, pattern):
    t = n//3
    d = t//3
    bonds = dict(zip((0,d,2*d,t+offset),pattern,strict=True))
    # The fundamental electric clover equals the sum of the two adjacent
    # sin(plaquette angles). Each nonzero sine is exactly a sign.
    electric = {j:sign for h,sign in bonds.items() for j in (h,h+1)}
    assert len(electric) == 8 and sum(bonds.values()) == 0
    return electric


def overlaps():
    for n in range(36,3001,3):
        for offset in (0,1):
            for pattern in ((1,-1,-1,1),(1,1,-1,-1)):
                e = pulses(n,offset,pattern)
                x = [sum(v*e.get((j+n//3+k)%n,0) for j,v in e.items()) for k in (-1,0,1)]
                expected = (1,2,1) if offset==0 else (0,1,2)
                assert x == [pattern[-1]*v for v in expected]
    print('Cyclic four-clover supports pass both parities and both placements.')


def spin_readings():
    for n,m,offset in product((36,39,57),(F(-1,2),F(-1,2592),F(1,2592)),(0,1)):
        t, a = n//3, 1+m
        kappa = (a-1/a)/2
        f,b = [a**(j-1)/(1+a**n) for j in (t,n-t)]
        for pattern in ((1,-1,-1,1),(1,1,-1,-1)):
            values = pulses(n,offset,pattern)
            electric = [F(values.get(j,0)) for j in range(n)]
            # The identities are homogeneous in the nonzero magnetic amplitude.
            magnetic = F(5,7)
            left,central,right = [row_at(t+k,n,a,electric,magnetic) for k in (-1,0,1)]
            c1,c2 = central[:2]
            t1,t2,s1,s2 = [(v-u)/2 for u,v in zip(left[2:],right[2:])]
            p,delta = t1*s2-t2*s1, c1*t2-c2*t1
            if offset == 0:
                assert delta == 8*kappa*F(pattern[-1],n)*magnetic**2*(f*f-b*b)
                assert p == kappa*delta != 0
            else:
                assert p-kappa*delta == 8*kappa*b*f*(a+1/a)/n**2 != 0
                x = F(2*pattern[-1],n)
                magnetic_den = 4*magnetic**2*x*(b*b/a+a*f*f)
                assert p == kappa*magnetic_den
                assert delta-magnetic_den == -8*b*f*(a+1/a)/n**2
    print('Native centered traces certify both independent contrast directions.')


def massless():
    # The p=2*pi/3 magnetic resolvent at m=0 has cosh(E)=8/5.
    # Solve the scalar thermal recurrence with the antiperiodic seam.
    a,c = F(5,2),F(8,5)
    for n in (36,39,57):
        coef,shift = [F(1),c],[F(0),-1/(2*a)]
        for _ in range(1,n):
            coef.append(2*c*coef[-1]-coef[-2])
            shift.append(2*c*shift[-1]-shift[-2])
        initial = -shift[n]/(1+coef[n])
        j = [k*initial+v for k,v in zip(coef,shift,strict=True)]
        t = n//3
        v = j[t-1]-j[t+1]
        assert j[n] == -j[0] and v > 0 and 2*(a-c) == F(9,5)
        # Scale by setting the magnetic mean square to one.
        magnetic_p, magnetic_d = F(9,5)*v*F(2,n), 2*v*F(2,n)
        electric_d = -F(4,n*n)
        sample = [(magnetic_p*F(h+k,2),magnetic_d*F(h+k,2)+electric_d*h*k)
                  for h,k in product((-1,1),repeat=2)]
        assert sum(x for x,y in sample) == sum(y for x,y in sample) == 0
        p2,pd,d2 = (sum(f(x,y) for x,y in sample)/4
                    for f in (lambda x,y:x*x,lambda x,y:x*y,lambda x,y:y*y))
        assert p2*d2-pd*pd == magnetic_p**2*electric_d**2/2 > 0
    print('Zero-mass thermal recurrence and full two-contrast covariance passed.')


def physical_fields():
    archive = Path(__file__).with_name('ward_temporal_center_fields.json.xz')
    records = json.loads(lzma.decompress(archive.read_bytes()))
    expected = {6129824:(36,209969,9425),6129828:(36,210225,9420),
                6129829:(42,411505,9448),6129826:(42,412273,9442),
                6129825:(48,213041,9466),6129827:(48,213297,9461)}
    cube_jobs = {209969:6129895,210225:6129896,411505:6129897,
                 412273:6129899,213041:6129898,213297:6129900}
    curvature_jobs = {209969:(6130417,8601,9997),210225:(6130418,8621,9997),
                      411505:(6130421,8498,9996),412273:(6130422,8525,9996),
                      213041:(6130420,8413,9995),213297:(6130419,8439,9996)}
    # sqrt(6)<5/2 and sqrt(3)<7/4. Use both in the stacked
    # cross-product operator error, with a half-grid per coordinate.
    product_error = 4*F(4,4096)*(1+F(2,4096))**3
    assert 5*(product_error+F(7,4*256)) < F(1,16)
    cold = {36:(F(96,10**7),F(103,10**27)),42:(F(71,10**7),F(303,10**28)),
            48:(F(155,10**8),F(574,10**32))}
    hot = {36:(6129993,F(1213,10**8),F(41,10**26),F(2,10**42)),
           42:(6129991,F(106,10**8),F(34,10**32),F(1,10**48)),
           48:(6129992,F(56,10**8),F(13,10**33),F(2,10**50))}
    assert len(records) == len(expected)
    for record in records:
        meta,raw = record['metadata'],record['raw']
        assert sha256(raw.encode()).hexdigest() == meta['output_sha256']
        row = json.loads(raw)
        n,seed,threshold = expected.pop(meta['job'])
        assert row['field_sha256'] == meta['field_sha256'] and meta['seed'] == seed
        assert meta['account'].startswith('COMPLETED|1|') and row['period'] == n
        assert row['units'] == 65536 and row['half_trace_error_per_face'] == '1/250'
        layers = row['temporal_layer_floor_sums']
        assert len(layers)==n and all(len(v)==3 for v in layers)
        least = F(min(min(v) for v in layers),65536*n**3)-F(1,250)
        assert floor(10000*least) == threshold and least > F(15,16)
        average = F(row['all_face_floor_sum'],65536*6*n**4)
        assert abs(average - F(float.fromhex(row['plaquette_header']))) < F(1,250)
        cube,output = record['cube_metadata'],record['cube_raw']
        assert cube['job']==cube_jobs.pop(seed) and cube['account'].startswith('COMPLETED|1|')
        assert all(cube[k]==meta[k] for k in ('seed','hot','configuration','field_sha256'))
        assert sha256(output.encode()).hexdigest()==cube['output_sha256']
        scan = json.loads(output)
        price = F(scan.pop('least_cube_pair_sum'),2*65536)-F(1,250)
        assert scan==row
        curvature,raw_curvature = record['curvature_metadata'],record['curvature_raw']
        job,spatial,all_planes = curvature_jobs.pop(seed)
        assert curvature['job']==job and curvature['account'].startswith('COMPLETED|1|')
        assert all(curvature[k]==meta[k] for k in ('seed','hot','configuration','field_sha256'))
        assert sha256(raw_curvature.encode()).hexdigest()==curvature['output_sha256']
        scan = json.loads(raw_curvature)
        counts = scan.pop('rounded_singular_above_j_over_16')
        assert scan==json.loads(output) and set(counts)=={'spatial','all'}
        for name,lower in (('spatial',spatial),('all',all_planes)):
            values = counts[name]
            assert len(values)==11 and all(type(v) is int and 0<=v<=n**4 for v in values)
            assert values==sorted(values,reverse=True)
            assert 10000*values[5]//n**4 == lower
        assert all(a<=b for a,b in zip(counts['spatial'],counts['all'],strict=True))
        if meta['hot']:
            job,q,limit,lower = hot.pop(n)
            receipt,raw = record['price_metadata'],record['price_raw']
            assert receipt['job']==job and receipt['account'].startswith('COMPLETED|1|')
            assert all(receipt[k]==cube[k] for k in ('seed','hot','configuration','field_sha256'))
            assert sha256(raw.encode()).hexdigest()==receipt['output_sha256']
            scan = json.loads(raw)
            floors = scan.pop('redistributed_floors')
            star = scan.pop('least_star_sum')
            assert len(floors)==16 and scan==json.loads(output)
            assert 0<=F(star,6)-max(floors)<74
            price = F(max(floors),65536)-F(1,250)
            star_upper = F(star,65536)+F(6,250)
            # A single link realizes these six faces. Its odds against
            # the empty defect set are at least N^(-8 star_upper).
            assert (lower/(1-lower))**1250 * n**ceil(10000*star_upper) < 1
        else:
            q,limit = cold[n]
        # With h rounded down to 1/10000, q > 80 N^(-8h).
        assert (80/q)**1250 < n**floor(10000*price)
        total = F(6*n**4,80)*q**6/(1-q)
        assert 0<total<1 and total/(1-total)<limit
    assert not expected and not cube_jobs and not hot and not curvature_jobs
    print('756 measured temporal layer sums on six Wilson fields exceed 15/16 per face.')
    print('Full-center upper bounds pass on six fields and single-link lower bounds on three.')
    print('Six curvature scans reproduce the base fields and both certified site fractions.')


def transfer():
    # Every local occupation is even. A tied minimum transfers zero.
    for prices in product(range(3),repeat=6):
        low,second = sorted(prices)[:2]
        shifts = [(second-low)//2*(1 if x==low else -1) for x in prices]
        for size in (2,4,6):
            assert all(sum(shifts[i] for i in indices)<=0 for indices in combinations(range(6),size))
    # Weighted two-point variance and its density-ratio floor.
    for w,v,x,y in product((F(1,7),F(1),F(9,2)),repeat=4):
        mean=(w*x+v*y)/(w+v)
        assert w*(x-mean)**2+v*(y-mean)**2 == w*v/(w+v)*(x-y)**2
        assert min(v/w,w/v)*(w+v)/4 <= w*v/(w+v)
    print('Even-cube transfers and weighted orbit variances passed.')


def flip_scores():
    # Two squares share edge zero. Their odds for positive parity are 3,5.
    squares = ((0,1,2,3),(0,4,5,6))
    configs = list(product((-1,1),repeat=7))
    def weight(z):
        return prod(odds for face,odds in zip(squares,(3,5))
                    if prod(z[i] for i in face)==1)
    norm = sum(map(weight,configs))
    mean = moment = score_moment = mixed = F(0)
    for z in configs:
        w = F(weight(z),norm)
        f = prod(z[j] for j in squares[0])-2*prod(z[j] for j in squares[1])
        ratios = [F(weight(z[:i]+(-z[i],)+z[i+1:]),weight(z)) for i in range(7)]
        score = sum(1-r for r in ratios)
        mean += w*f
        moment += w*f*f
        score_moment += w*score**2
        mixed += w*score*f
    assert mixed==8*mean and mixed*mixed <= (moment-mean**2)*score_moment
    for n in (36,39,42,48,60):
        m=6*n
        assert prod(F(2*j,m) for j in (2,4,6,8))==F(6144,m**4)
    for n in range(72,901,3):
        k=2*(n//8+1)
        signs=[-1 if h<k else 1 for h in range(n)]
        # Twice the clover multiplier keeps this recurrence integral.
        values=[v+signs[h-1] for h,v in enumerate(signs)]
        assert all(sum(v*values[(h+lag)%n] for h,v in enumerate(values))==4*(n-4*k)
                   for lag in range(n//3-1,n//3+2))
    for b,f,k in product((F(2,3),F(3,4)),(F(4,7),F(1,8)),(0,1)):
        for magnetic in ((1,2),(2,3)):
            probe=[((0,1),2),(magnetic,3)]
            for mark in ([((1,),2)], [((1,),-2),((0,)+magnetic,3)], probe):
                together=reader(mark,probe,b,f,k)
                same_planes=sum(reader([entry],[leaf],b,f,k) for entry in mark for leaf in probe
                                if (entry[0] in ((0,1),(1,)))==(leaf[0]==(0,1)))
                assert together==same_planes
                reference=[((1,2) if word==magnetic else (0,1,2) if word==(0,)+magnetic else word,v)
                           for word,v in mark]
                assert together==reader(reference,[((0,1),2),((1,2),3)],b,f,k)
    print('Flip-score integration, layer degrees and sign-reversing blocks passed.')


if __name__ == '__main__':
    characters()
    overlaps()
    spin_readings()
    massless()
    transfer()
    flip_scores()
    physical_fields()
