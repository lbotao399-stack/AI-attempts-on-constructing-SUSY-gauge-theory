"""Enclose ordered current readings for every mass in the original period-36 cap."""
from base64 import b64decode
from fractions import Fraction as F
from hashlib import sha256
from math import prod

from check_rhmc_ward_continued_fields import read_receipt
from check_rhmc_ward_multiperiod import decimal_bounds
from check_ward_neighbor_squares import square_coefficients, upper_endpoint
from check_ward_thermal_planes import load, read_planes
from check_winding_origins import add, difference, half, times


def bernstein_product(offsets, width=1):
    """Coefficients of the product of (offset + width*x) on the unit interval."""
    coefficients = [F(1)]
    for offset in offsets:
        degree = len(coefficients)
        extended = [F(0)] + coefficients + [F(0)]
        coefficients = [(extended[i+1]*offset*(degree-i) + extended[i]*(offset+width)*i)/degree
                        for i in range(degree+1)]
    return coefficients


def cap_bounds(samples, gap, weights, cell_indices=range(-4,4), width=1):
    scale = 10368
    nodes = sorted(samples)
    assert width > 0 and nodes and gap + F(nodes[0], scale) > 0
    cells = []
    for left in cell_indices:
        assert gap + F(left, scale) > 0
        # On a cell a product of linear factors is evaluated in the positive
        # Bernstein basis. The rational denominator has one additional degree.
        denominator = bernstein_product((2*scale*gap+left+j for j in nodes),width)
        degree = len(nodes)
        numerator = [[F(0),F(0)] for _ in range(degree+1)]
        for j in nodes:
            factors = [left-i for i in nodes if i != j]
            coefficient = prod(2*scale*gap+j+i for i in nodes)/prod(j-i for i in nodes if i != j)
            basis = [F(0),*bernstein_product(factors,width),F(0)]
            for k in range(degree+1):
                elevated = (k*basis[k] + (degree-k)*basis[k+1])/degree
                factor = coefficient*elevated
                a, b = sorted(factor*v for v in weights(samples[j]))
                numerator[k][0] += a
                numerator[k][1] += b
        assert min(denominator) > 0
        bounds = [(a/d,b/d) for (a,b),d in zip(numerator,denominator,strict=True)]
        radius = 72/(gap+F(left,scale))
        for j in nodes:
            radius *= max(abs(left-j),abs(left+width-j))/(2*scale*gap+left+j)
        cells.append((min(a for a,b in bounds)-radius, max(b for a,b in bounds)+radius))
    return min(a for a,b in cells),max(b for a,b in cells)


def mass_nodes():
    previous = load('rhmc_ward_continued_fields.json.xz')
    header,*quarter = read_receipt(previous['starts']['b08-abs02-36-3'])
    assert [row['origin'] for row in quarter] == [0,9,18,27]
    digest = header['sha256']
    assert digest == 'e9bfbb8cdf363322a3e18fd8351a692f5a6c4fcf7809a7c4dad7c4ed884f3e46'
    pilot = read_receipt(load('ward_thermal_planes36.json.xz')['b08-diagonal03-36-3-0'])
    assert [(r['origin'],r['field_sha256']) for r in pilot] == [(h,digest) for h in (0,9,18,27)]
    rows = {-4: pilot[-1]['ward']}
    package = load('ward_mass_planes36.json.xz')
    assert sha256(b64decode(package['solver_tar_xz_base64'],validate=True)).hexdigest() == 'f74345ecc628e322a593dd43c165af5cdeb7bb7096f587a80142a2640bf701fa'
    assert sha256(package['launcher'].encode()).hexdigest() == '4e483c40c97ae922f7f58f77ddee3f0b8c378b3d8891d763be05830afd253c8f'
    assert sha256(package['worker_template'].encode()).hexdigest() == '753ad001f0d4847f48c5cbbda147f8181e68af9a4347aa7ecf905646f3278bf5'
    extra = package['jobs']
    assert len(extra) == 2 and len({r['job'] for r in extra.values()}) == 2
    for shard,expected in enumerate((range(-3,1),range(1,5))):
        record = extra[f'b08-massplanes03-36-3-{shard}']
        assert record['exit']=='0' and record['account'].startswith('COMPLETED|7|')
        values = read_receipt(record)
        assert [r['numerator'] for r in values] == list(expected)
        for r in values:
            assert (r['denominator'],r['origin'],r['field_sha256']) == (10368,27,digest)
            rows[r['numerator']] = r['ward']
    assert sorted(rows) == list(range(-4,5))
    floors = {F(float.fromhex(v.split()[1])) for raw in rows.values()
              for v in raw.splitlines() if v.startswith('spatial_floor ')}
    gap, = floors
    assert gap > F(1,100) and 1/(gap-F(1,2592)) < 78
    return {j:read_planes(raw,27,mass=F(j,10368)) for j,raw in rows.items()},gap


def main():
    samples,gap = mass_nodes()
    # The previously verified center probability on this field applies at every valence mass.
    q = F(1,30000)
    total = F(6*36**4,80)*q**6/(1-q)
    lift_error = 2*72*78*total/(1-total)
    def lifted(weights):
        a,b = cap_bounds(samples,gap,weights)
        return a-lift_error,b+lift_error

    signatures = []
    for lag in (-1,0,1):
        for spin in (-1,1):
            electric,magnetic = [lifted(lambda f,k=k: f[lag,spin,k,k]) for k in 'EB']
            mixed = lifted(lambda f: half(add(f[lag,spin,'E','B'],f[lag,spin,'B','E'])))
            det = difference(times(electric,magnetic),times(mixed,mixed))
            marks = [decimal_bounds(interval,10**12) for interval in (electric,magnetic)]
            if lag == spin == -1:
                assert marks[0] == (-28267689,-28069125)
            if spin < 0:
                assert max(electric[1],magnetic[1]) < 0
            else:
                assert min(electric[0],magnetic[0]) > 0
            assert det[0] > 0 or det[1] < 0
            signatures.append(1 if det[0] > 0 else -1)
            if lag == 1 and spin == -1:
                assert det[0]/(-electric[0]-magnetic[0]) > F(23,10**8)
            print(lag,spin,'diagonals x 1e12',marks,'det x 1e17',decimal_bounds(det,10**17))
    assert signatures == [-1,1,-1,1,1,1]
    coefficients = {}
    for weight,v in ((21,(0,1,0,-1)),(1,(0,3,1,-3)),(2,(1,3,1,-3))):
        for key,c in square_coefficients(-1,v).items():
            coefficients[key] = coefficients.get(key,0)+weight*c
    assert sum(map(abs,coefficients.values())) == 237
    opposite = {key:-c for key,c in coefficients.items()}
    bounds = lifted(lambda table: (-upper_endpoint(opposite,table),upper_endpoint(coefficients,table)))
    assert decimal_bounds(bounds,10**12) == (-233153,-232035)
    print('237-normalized ordered square x 1e12',decimal_bounds(bounds,10**12))

    scan, = read_receipt(load('rhmc_ward_continued_fields.json.xz')['center_prices']['3'])
    assert scan['field_sha256'] == 'e9bfbb8cdf363322a3e18fd8351a692f5a6c4fcf7809a7c4dad7c4ed884f3e46'
    assert scan['all_face_floor_sum'] == 625112001831 and scan['units'] == 65536
    assert F(scan['half_trace_error_per_face']) == F(1,250)
    radius = F(1,2**47)
    assert gap-F(1,2592)-16*radius > F(1,79)
    assert 2*(2*24*6*79+36*79**2*16) < 2**23
    assert 6-F(scan['all_face_floor_sum'],65536*36**4)+F(6,250)+24*radius < F(7,20)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    main()
