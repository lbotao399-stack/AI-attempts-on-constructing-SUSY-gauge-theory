"""Exact rational replay of matched heavy-mass Ward clocks."""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import json
import lzma
import math
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from check_winding_origins import add, difference, times, half, determinant
from check_rhmc_ward_first_batches import mean

def box(values):
    a, b = [Fraction(float.fromhex(v)) for v in values]
    assert a <= b
    return a, b

def intersects(a, b):
    return max(a[0], b[0]) <= min(a[1], b[1])

def read(raw, n, expected_origin=0):
    planes, rows, solves = {}, [], set()
    lower = None
    origin = None
    for line in raw.splitlines():
        tag, *v = line.split()
        if tag == 'converted':
            assert int(v[0]) == n
            origin = int(v[1])
        elif tag == 'adjoint_radii':
            assert v[4] == 'lower'
            radii = [Fraction(float.fromhex(x)) for x in v[:4]]
            lower = Fraction(float.fromhex(v[5]))
            assert all(x >= 0 for x in radii) and 0 < lower <= Fraction(1,2)-sum(radii)
        elif tag in ('solve','plane_solve'):
            assert v[0] == '-0.5' and float(v[3]) <= 1e-13*float(v[4])
            solves.add((tag,int(v[1])))
        elif tag == 'cert_plane_gram':
            mass, shift, spin, sink, source = v[:5]
            assert mass == '-0.5'
            key = int(shift), int(spin), sink, source
            assert key not in planes
            planes[key] = box(v[5:7]), box(v[7:])
        elif tag == 'cert_row':
            assert int(v[0]) == len(rows)
            rows.append((box(v[1:3]),box(v[3:])))
    assert set(planes) == set(product((-1,0,1),(-1,1),'EB','EB'))
    assert solves == set(product(('solve','plane_solve'), range(4)))
    assert len(rows) == 3 and origin == expected_origin and lower is not None
    return planes, rows, lower

def readings(planes, rows=None):
    # Ordered real four-leaf readings per output spin. Accumulate the original
    # rows again from the plane decomposition before taking any products.
    def at(k, s, x, y):
        return planes[k,s,x,y][0]
    def full(k, s):
        return add(add(at(k,s,'E','E'), at(k,s,'E','B')),
                   add(at(k,s,'B','E'), at(k,s,'B','B')))
    def spin_pair(f):
        return add(f(1),f(-1)), difference(f(1),f(-1))
    def slope(f):
        return spin_pair(lambda s: half(difference(f(1,s),f(-1,s))))
    c2,c1 = spin_pair(lambda s: full(0,s))
    dc2,dc1 = slope(full)
    tau = slope(lambda k,s: add(at(k,s,'E','E'),at(k,s,'E','B')))
    supercurrent = (difference(dc2,add(tau[0],tau[0])),
                    difference(dc1,add(tau[1],tau[1])))
    reconstructed = ((c1,c2),tau,supercurrent)
    if rows is None:
        rows = reconstructed
    else:
        for direct, split in zip(rows, reconstructed, strict=True):
            assert all(intersects(a,b) for a,b in zip(direct,split,strict=True))
    diagonal = slope(lambda k,s: difference(at(k,s,'E','E'),at(k,s,'B','B')))
    odd = slope(lambda k,s: difference(at(k,s,'E','B'),at(k,s,'B','E')))
    return (dc2,dc1), diagonal, odd, rows

def estimates(left, right):
    full, diagonal, odd, direct = left
    rfull, rdiagonal, rodd, rdirect = right
    def contrast(x, y):
        return half(difference(times(x[1],y[0]),times(x[0],y[1])))
    raw = mean([determinant(direct[1],rdirect[2]),determinant(rdirect[1],direct[2])])
    reflected = mean([contrast(full,rdiagonal),contrast(rfull,diagonal)])
    correction = mean([contrast(full,rodd),contrast(rfull,odd)])
    assert intersects(raw,add(reflected,correction))
    return raw, reflected, correction

def compare(left, right, shifts, reflected):
    count = 0
    for key, (re, im) in left.items():
        k, s, x, y = key
        if k in shifts:
            t, u = right[(k,s,y,x) if reflected else key]
            assert intersects(re,t)
            assert intersects(im,(-u[1],-u[0]) if reflected else u)
            count += 1
    return count

def report(n, runs):
    expected_seeds = {12:[613291,613547,613803,614059],36:[906871,907127]}
    assert [entry['seed'] for entry in runs] == expected_seeds[n]
    fields = []
    aligned_fields = []
    floors = []
    digests = set()
    reflected_checks = solver_checks = 0
    for entry in runs:
        p, r, g = read(entry['ward'], n)
        origins = {0:p}
        common = {0}
        if n == 36:
            common.update((9,18,27))
        for origin, raw in entry['origins'].items():
            o = int(origin)
            q, s, g_origin = read(raw,n,o)
            assert g == g_origin
            readings(q,s)
            origins[o] = q
        assert set(origins) == common | {(o-1)%n for o in common}
        # Use the same four or one origins for both estimators; only the
        # later clock's source translates by one in the aligned version.
        def average_planes(aligned):
            return {key: tuple(mean([origins[(o-int(aligned and key[0]==1))%n][key][part]
                                    for o in sorted(common)]) for part in (0,1)) for key in p}
        fields.append(readings(average_planes(False)))
        aligned_fields.append(readings(average_planes(True)))
        readings(p,r)
        floors.append(g)
        digests.add(entry['field_sha256'])
        inp = entry['input'].splitlines()
        for line in (' mass = -0.5','mes:mass = -0.5','eva:mass = -0.5',' n = 1',' d = 4',
                     'gauge start = unit','last conf = +1','tlen = 0.01',f"rlx_seed = {entry['seed']}"):
            assert line in inp
        assert float(next(line for line in inp if line.startswith(' beta =')).split('=')[1]) == 4*math.log(n)
        log = entry['trajectory']
        assert log.count('Configuration accepted.') == 1 and 'type = rhmc, mass = -0.500000' in log
        assert '-DBC_T_ANTIPERIODIC' in log and '-DREPR_ADJOINT' in log
        for shift, raw in entry.get('reflected',{}).items():
            q,_,_ = read(raw,n)
            reflected_checks += compare(p,q,[int(shift)],True)
        for origin,raw in entry.get('common_reflection',{}).items():
            o = int(origin)
            assert o in (0,n-1)
            q,_,_ = read(raw,n,o)
            shift = -1 if o == 0 else 1
            reflected_checks += compare(origins[o],q,[shift],True)
        if 'fft' in entry:
            q,s,_ = read(entry['fft'],n)
            solver_checks += compare(p,q,(-1,0,1),False)
            assert all(intersects(a,b) for row1,row2 in zip(r,s) for a,b in zip(row1,row2))
    assert len(digests) == len(fields) == len({r['seed'] for r in runs})
    def rounded(x,scale):
        return math.floor(x[0]*scale), math.ceil(x[1]*scale)
    print(n, 'fields',len(fields),'gap >',math.floor(min(floors)*1000),'/1000',
          'reflected entries',reflected_checks,'FFT entries',solver_checks)
    assert (reflected_checks,solver_checks) == {12:(32,24),36:(16,0)}[n]
    expected = {
        (12,'fixed'): [(62018981,62019226),(87291113,87291173),(-25272062,-25272018)],
        (12,'aligned'): [(54253167,54253360),(65132461,65132516),(-10879245,-10879205)],
        (36,'fixed'): [(-3048,-2652),(-3078,-2956),(142,193)],
        (36,'aligned'): [(10220,10565),(11419,11526),(-1103,-1057)],
    }
    for label, values in [('fixed', fields), ('aligned', aligned_fields)]:
        pairs = [estimates(a,b) for a,b in combinations(values,2)]
        means = [mean(z) for z in zip(*pairs)]
        scale = 10**22 if n == 12 else 10**26
        bounds = [rounded(x,scale) for x in means]
        assert bounds == expected[n,label]
        print(label,'scale',scale,'raw, reflected, correction',*bounds)
        print('reflected positive/negative pairs',sum(v[1][0]>0 for v in pairs),sum(v[1][1]<0 for v in pairs))

if __name__ == '__main__':
    receipt = json.loads(lzma.decompress((here/'heavy_ward_reflection.json.xz').read_bytes()))
    assert set(receipt) == {'12','36'}
    for n, runs in receipt.items():
        report(int(n),runs)
