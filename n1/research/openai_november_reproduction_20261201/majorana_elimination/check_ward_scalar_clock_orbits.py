"""Complete source-time averages and exact scalar-transfer distances at period 36."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import ceil, comb, floor
from pathlib import Path
import sys
from sympy import Matrix, Poly, oo, symbols

sys.path.insert(0,str(Path(__file__).resolve().parent))
from check_ward_earlier_orbits import complete
from check_ward_earlier_planes import clock_samples
from check_ward_thermal_planes import load, read_receipt, certified_planes
from check_rhmc_ward_continued_fields import certified
from check_rhmc_ward_first_batches import mean
from check_heavy_ward_reflection import readings
from check_winding_origins import add, difference, half, times


def field_orbits():
    previous = clock_samples()
    result = complete()
    archive = load('ward_scalar_clock_orbits36.json.xz')
    assert set(archive['sources']) == {'wardorbit04.py','orbit03.py'}
    for source in archive['sources'].values():
        assert sha256(source['text'].encode()).hexdigest() == source['sha']
    jobs = set()
    shifts = range(-12,24)
    for chain in (0,2,3,5,7):
        digest, sources = previous[chain]
        extra = [h for h in range(36) if h not in sources]
        for shard in range(8):
            receipt = archive['jobs'][f'b08-wardorbit04-36-{chain}-{shard}']
            assert receipt['exit']=='0' and receipt['account'].startswith('COMPLETED|16|')
            assert receipt['job'] not in jobs
            jobs.add(receipt['job'])
            for h,row in zip(extra[shard::8], read_receipt(receipt),strict=True):
                assert row['field_sha256']==digest and row['origin']==h and h not in sources
                raw=row['ward']
                direct = certified(raw,h,36,-1)
                plane = certified_planes(raw,F(-1,2592),shifts)
                readings(plane,direct)
                sources[h] = {key:value[0] for key,value in plane.items()}
        assert set(sources)==set(range(36))
        result[chain] = {key:mean([source[key] for source in sources.values()]) for key in sources[0]}
    assert len(jobs)==len(archive['jobs'])==40
    assert set(result)==set(range(8)) and len({item[0] for item in previous.values()})==8
    return [result[chain] for chain in range(8)]


def price_enclosures(fields, spin, group, forms):
    """Solve Xp = -1 for every exact matrix in the certified measurement boxes."""
    q = F(1,30000)
    tail = 6*36**4*q**6 / (80*(1-q))
    lift = F(1,10**17)
    assert 4*36*105*max(F(103,10**27),F(41,10**26),tail/(1-tail)) < lift
    assert len(fields)==len(forms)==8
    intervals = []
    for field in fields:
        row = []
        for form in forms:
            assert min(form)>=3 and max(form)<=33 and sum(map(abs,form.values()))==1
            values = [
                sum(c*field[k-12,spin,group,group][end if c>=0 else 1-end]
                    for k,c in form.items()) + (2*end-1)*lift
                for end in (0,1)
            ]
            row.append(values)
        intervals.append(row)
    center = Matrix([[10**12*(a+b)/2 for a,b in row] for row in intervals])
    radius = Matrix([[10**12*(b-a)/2 for a,b in row] for row in intervals])
    inverse = center.inv()
    price = -inverse*Matrix.ones(8,1)
    variation = inverse.applyfunc(abs)*radius
    majorant = (Matrix.eye(8)-variation).inv()
    assert min(majorant)>=0
    error = majorant*variation*price.applyfunc(abs)
    assert all(abs(w)>r for w,r in zip(price,error,strict=True))
    return price,error


def clock_distance(fields, spin, clocks):
    """L-infinity distance in trillionths for one electric eight-clock panel."""
    assert len(clocks)==len(set(clocks))==8 and tuple(sorted(clocks))==clocks
    price,error = price_enclosures(fields,spin,'E',[{k:1} for k in clocks])
    q = symbols('q')
    # Lower each monomial coefficient before taking Sturm root counts.
    terms = [floor(10**15*(w-r))*q**(k-clocks[0])
             for k,w,r in zip(clocks,price,error,strict=True)]
    polynomial = Poly(sum(terms),q)
    assert polynomial.degree()==clocks[-1]-clocks[0]
    assert polynomial.eval(0)>0 and polynomial.LC()>0 and polynomial.count_roots(0,oo)==0
    norm = sum(map(abs, price))
    uncertainty = sum(error)
    return floor(1/(norm+uncertainty)), ceil(1/(norm-uncertainty))


def stencil_floor(fields, spin, group, tests):
    """Lower bound in trillionths in the original clock coordinates."""
    forms = []
    for start,degree,step in tests:
        assert degree>=0 and degree%2==0 and step>=1
        forms.append({start+i*step:F((-1)**(degree-i)*comb(degree,i),2**degree)
                      for i in range(degree+1)})
    price,error = price_enclosures(fields,spin,group,forms)
    assert min(price-error)>0
    clocks = sorted(set().union(*(form.keys() for form in forms)))
    transform = Matrix([[form.get(k,0) for form in forms] for k in clocks])
    # A convex norm attains a maximum on a box at one of its vertices.
    vertices = product(*[(w-r,w+r) for w,r in zip(price,error,strict=True)])
    norm = max(sum(map(abs,transform*Matrix(v))) for v in vertices)
    return floor(1/norm)


def full_spin_rows(fields, clocks, plane_error, target):
    """Enclose the sum of all four ordered plane channels at each adjacent lag."""
    full = {}
    for i, field in enumerate(fields):
        for lag, spin in product(range(min(clocks)-1,max(clocks)+2), (-1,1)):
            marks = [field[lag-target,spin,x,y] for x,y in product('EB',repeat=2)]
            full[i,lag,spin] = (sum(a for a,b in marks)-4*plane_error,
                                sum(b for a,b in marks)+4*plane_error)
    return full


def ordered_wronskians(fields, clocks, plane_error, target=12):
    """Use one normalized full-spin factor per history and offsets from the measured target."""
    full = full_spin_rows(fields, clocks, plane_error, target)
    ordered = {}
    for i,k,lag in product(range(len(fields)), range(len(fields)), clocks):
        terms = []
        for spin in (-1,1):
            slope = half(difference(full[k,lag+1,-spin], full[k,lag-1,-spin]))
            terms.append(times(full[i,lag,spin], slope))
        lo, hi = add(*terms)
        ordered[i,k,lag] = -2*hi, -2*lo
    return ordered


def three_clock_boxes(ordered, field_count, distinct):
    boxes = []
    for lag in (11,12,13):
        lo, hi = mean([ordered[i,k,lag] for i,k in product(range(field_count), repeat=2)
                       if not distinct or i != k])
        boxes.append((floor(lo*10**18), ceil(hi*10**18)))
    return boxes


def physical_wronskians(fields):
    q = F(1,30000)
    tail = 6*36**4*q**6 / (80*(1-q))
    lift = F(1,10**17)
    assert 4*36*105*max(F(103,10**27), F(41,10**26), tail/(1-tail)) < lift
    ordered = ordered_wronskians(fields, range(7,18), lift)
    for distinct in (True, False):
        boxes = three_clock_boxes(ordered, len(fields), distinct)
        expected = ([(-203526850,-203521470),(-41836707,-41834019),(-8969983,-8968550)]
                    if distinct else
                    [(-243484582,-243479195),(-49964451,-49961759),(-11042686,-11041251)])
        assert boxes == expected
        print('W at lags 11, 12, 13 / 1e-18, distinct pairs' if distinct else
              'W at lags 11, 12, 13 / 1e-18, all ordered pairs', boxes)
    return ordered


def pair_clock_shapes(ordered):
    tests = ((7,F(1,3),1), (10,F(7,24),6), (10,F(1,3),22), (12,F(1,4),49),
             (13,F(7,24),163), (14,F(7,24),125), (15,F(7,24),63))
    coefficients = {}
    for j, q, weight in tests:
        for lag, value in zip(range(j,j+3), (q*q,-2*q,1)):
            coefficients[lag] = coefficients.get(lag,0) + weight*value
    norm = sum(map(abs,coefficients.values()))
    assert norm == F(199721,576)
    upper = {}
    for i in range(8):
        for k in range(i,8):
            total = 0
            for lag, c in coefficients.items():
                pair = mean([ordered[i,k,lag], ordered[k,i,lag]])
                total += c*pair[int(c>0)]/(18-lag)
            upper[i,k] = total/norm
    assert max(upper, key=upper.get) == (5,6)
    assert max(upper.values()) < -F(16715,10**18)

    # Three positive coefficients reproduce the three readings of pair (0,2).
    gaps = (F(2),F(4),F(32))
    inverse = Matrix([[(q**h-q**-h)/2 for q in gaps] for h in (7,6,5)]).inv()
    triple = [mean([ordered[0,2,j], ordered[2,0,j]]) for j in (11,12,13)]
    boxes = []
    for row, scale in enumerate((10**21,10**23,10**29)):
        lo = hi = 0
        for coeff, interval in zip(inverse.row(row), triple):
            ends = [coeff*v for v in interval]
            lo += min(ends)
            hi += max(ends)
        boxes.append((floor(lo*scale), ceil(hi*scale)))
    assert boxes == [(7823028,7849235),(3067172,3119602),(11241174,11258939)]
    print('Positive three-gap coefficients at (0,2):', boxes)
    print('All 36 symmetrized pairs violate the normalized seven-test sum by >16715/1e18')


def verify():
    fields = field_orbits()
    pair_clock_shapes(physical_wronskians(fields))
    panels = {-1:(10,11,12,13,15,16,18,19), 1:(6,7,8,10,11,12,15,16)}
    for spin,clocks in panels.items():
        distance = clock_distance(fields,spin,clocks)
        print(spin,'electric clock distance:',distance)
        assert distance=={-1:(58272,58330),1:(6417,6435)}[spin]
    stencils = {
        'E':[(5,8,1),(7,6,1),(7,2,2),(9,4,1),(14,2,4),(16,2,2),(24,2,2),(25,2,2)],
        'B':[(6,8,1),(9,2,2),(11,4,1),(13,2,2),(16,8,1),(18,4,1),(18,10,1),(21,12,1)]
    }
    for spin in (-1,1):
        for group,tests in stencils.items():
            if spin==1:
                tests=[(36-(k+d*h),d,h) for k,d,h in tests]
            bound = stencil_floor(fields,spin,group,tests)
            assert bound=={(-1,'E'):73689,(1,'E'):73689,(-1,'B'):1897,(1,'B'):1897}[spin,group]
            print(spin,group,'all-clock lower bound:',bound)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    verify()
