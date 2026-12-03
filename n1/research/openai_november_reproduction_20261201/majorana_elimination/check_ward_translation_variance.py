"""Rational orbit-rank and fixed-action Ward certificates on the original mass cap."""
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_conditional_ward_envelope import PACKET, REVISION
from check_winding_origins import add, determinant, difference, times
from check_heavy_ward_time_orbits import load, read


def positive_definite(matrix):
    """Exact symmetric elimination. Each positive pivot leaves a Schur complement."""
    while matrix:
        pivot = matrix[0][0]
        if pivot <= 0:
            return False
        matrix = [[matrix[i][j] - matrix[i][0]*matrix[0][j]/pivot
                   for j in range(1,len(matrix))] for i in range(1,len(matrix))]
    return True


def certify_covariance(rows, midpoint_floor, allowed_error):
    count = len(rows)
    centers = [[F(round(1000*(lo+hi)/2),1000) for lo,hi in row] for row in rows]
    means = [sum(column)/count for column in zip(*centers, strict=True)]
    cols = [[row[i]-means[i] for row in centers] for i in range(6)]
    shifted = [[sum(x*y for x,y in zip(col,other,strict=True))/count
                - (midpoint_floor**2 if i==j else 0)
                for j,other in enumerate(cols)] for i,col in enumerate(cols)]
    assert positive_definite(shifted)
    error_sq = sum(max(abs(x-lo),abs(x-hi))**2 for row,center in zip(rows,centers,strict=True)
                   for (lo,hi),x in zip(row,center,strict=True))/count
    assert error_sq < allowed_error**2


def abs_bound(interval):
    return max(map(abs, interval))


def certify_triangle(rows, image_radius):
    # At mean(tau)=0 the barycentric weights are the three signed opposite areas.
    areas = [determinant(rows[i][2:4],rows[j][2:4]) for i,j in ((1,2),(2,0),(0,1))]
    orientation = 1 if areas[0][0] > 0 else -1
    areas = [sorted(orientation*x for x in area) for area in areas]
    assert min(a for a,b in areas) > 0
    weights = [(a/(a+sum(v[1] for j,v in enumerate(areas) if j!=i)),
                b/(b+sum(v[0] for j,v in enumerate(areas) if j!=i)))
               for i,(a,b) in enumerate(areas)]
    mean = [tuple(map(sum,zip(*(times(w,r[j]) for w,r in zip(weights,rows,strict=True)))))
            for j in range(6)]
    cross = determinant(mean[:2],mean[4:])
    assert cross[0]*cross[1] > 0
    slopes = [[difference(v,z) for v,z in zip(row,rows[2],strict=True)] for row in rows[:2]]
    jac_p = [determinant(r[2:4],mean[4:]) for r in slopes]
    jac_d = [determinant(mean[:2],r[2:4]) for r in slopes]
    det_floor = min(map(abs,cross))*sum(a for a,b in areas)
    inverse_norm = max(abs_bound(jac_d[1])+abs_bound(jac_p[1]),
                       abs_bound(jac_d[0])+abs_bound(jac_p[0]))/det_floor
    curvature = 0
    for left,right in ((2,4),(0,2)):
        def wedge(u,v):
            return determinant(u[left:left+2],v[right:right+2])
        u,v = slopes
        curvature = max(curvature, abs_bound(wedge(u,u))+abs_bound(wedge(v,v))
                        +abs_bound(add(wedge(u,v),wedge(v,u))))
    radius = min(1/(2*curvature*inverse_norm), min(a for a,b in weights)/3)
    assert radius/inverse_norm - curvature*radius**2 > image_radius


def certify_fixed_mass_root(curves):
    from replay_mass_curve import evaluate, num_tangent, ward

    # The complete center sum and the normalized open adjoint tube at radius
    # 2^-96 cost less than 2^-52 per projected row and scaled-mass derivative.
    radius = F(1,2**96)
    pad = F(1,2**52)
    assert (2**34+2**20)*radius + F(1,2**53) < pad
    def enclosed(curve, cell, derivative=False):
        return [(a-pad,b+pad) for a,b in evaluate(curve,cell,derivative)]

    # (origins, weights in thousandths, orientation of dP/dw,
    #  scaled denominator bounds, bounds for the derivative of the fitted mass)
    families = [
        (2,5,777,789,783,(-500,250), 1,(-738690,-718011),(F(-261,100),F(-184,100))),
        (0,6,691,699,695,(-630,400), 1,(35004,39776),(F(532,100),F(1086,100))),
        (1,7,321,331,326,(-800,970),-1,(33098,38449),(F(-1102,100),F(-252,100))),
        (7,8,196,210,203,(-710,500), 1,(-298658,-283997),(F(218,100),F(344,100))),
    ]

    def at_weight(left, right, weight):
        return [tuple((1-weight)*a+weight*b for a,b in zip(u,v,strict=True))
                for u,v in zip(left,right,strict=True)]

    for i,j,low,high,example,bracket,orientation,den_bounds,slope_bounds in families:
        # At the recorded fixed weight these two mass values bracket the unique zero.
        signs = []
        for endpoint in bracket:
            point = (F(endpoint,1000),)*2
            left,right = (enclosed(curves[h],point) for h in (i,j))
            p = ward(at_weight(left,right,F(example,1000)))[0]
            assert p[0]*p[1] > 0
            signs.append(p[0] > 0)
        assert signs[0] != signs[1]
        for k in range(16):
            cell = F(k,8)-1,F(k+1,8)-1
            left,right = (enclosed(curves[h],cell) for h in (i,j))
            dl,dr = (enclosed(curves[h],cell,True) for h in (i,j))
            dw = [difference(v,u) for u,v in zip(left,right,strict=True)]
            for weight,side in ((low,-orientation),(high,orientation)):
                value = ward(at_weight(left,right,F(weight,1000)))[0]
                assert min(side*x for x in value) > 0
            for step in range(low,high):
                w,v = F(step,1000),F(step+1,1000)
                def enclose(u,z):
                    a,b = at_weight(u,z,w),at_weight(u,z,v)
                    return [(min(x[0],y[0]),max(x[1],y[1])) for x,y in zip(a,b,strict=True)]
                rows, derivative = enclose(left,right),enclose(dl,dr)
                p,den = ward(rows)
                assert den_bounds[0] < den[0]*10**18 <= den[1]*10**18 < den_bounds[1]
                assert min(orientation*x for x in num_tangent(rows,dw)) > 0
                dt = add(determinant(derivative[:2],rows[2:4]),
                         determinant(rows[:2],derivative[2:4]))
                top = difference(times(num_tangent(rows,derivative),den),times(p,dt))
                # t=2592m in the polynomial archive.
                slope = times(top,sorted(2592/x**2 for x in den))
                assert slope_bounds[0] < slope[0] <= slope[1] < slope_bounds[1]
        print('mass-independent placements',i,j,'weights',low,high)


def cap(directory):
    from replay_mass_curve import evaluate, read_curves, records
    from replay_center_root import center_probability, field_identity
    from replay_complete_curve import mean_curve
    fixtures = [
        ('complete_cold36.xz',36,16000320,0,(0,2,6),239,73,91),
        ('complete_hot36.xz',36,16000321,1,(0,1,6),354,31,263),
        ('complete_cold39.xz',39,16000322,0,(2,9,12),364,90,157),
    ]
    for name,n,seed,hot,triple,midpoint,error,square in fixtures:
        path = directory/name
        assert all(F(float.fromhex(raw.splitlines()[0].split()[-1].decode())) - F(1,2592) > F(1,800)
                   for _,raw in records(path,True))
        curves = read_curves(path,require_digest=True)
        assert set(curves) == {(n,seed,hot,8,h) for h in range(n)}
        offsets = (0,n//4,n//2,3*n//4)
        placements = [mean_curve([curves[n,seed,hot,8,(h+k)%n] for k in offsets])
                      for h in range(9 if n==36 else n)]
        rows = [[(a*10**9,b*10**9) for a,b in evaluate(curve,(F(-1),F(1)))]
                for curve in placements]
        if seed == 16000320:
            meta = (directory/'center_field36.txt').read_text().split()
            evidence = dict(zip(meta[5::2],meta[6::2],strict=True))
            assert field_identity(path,range(n)) == evidence['untranslated_sha256']
            floor = F(float.fromhex(evidence['cube_pair']))
            assert floor-4*F(1,2**96) > F(131,250)
            assert center_probability(floor-4*F(1,2**96)) < F(3,10**23)
            raw_bound = max(abs(x) for curve in curves.values()
                            for entry in evaluate(curve,(F(-1),F(1))) for x in entry)
            assert raw_bound + 2**34*F(1,2**96) + F(1,2**53) < F(1,2**17)
            certify_fixed_mass_root(placements)
        certify_covariance(rows,F(midpoint,10),F(error,10))
        certify_triangle([rows[h] for h in triple],square)
        print(name,'square radius in 10^-18 units',square)


def heavy():
    original = load('heavy_ward_reflection.json.xz')['36']
    supplement = load('heavy_ward_time_orbits.json.xz')
    for i,(run,extra) in enumerate(zip(original,supplement,strict=True)):
        assert run['seed'] == extra['seed'] == (906871,907127)[i]
        assert run['field_sha256'] == extra['field_sha256']
        records = {'0':run['ward'],**run['origins'],**extra['origins']}
        assert len(run['origins'])+len(extra['origins'])+1 == len(records) == 36
        direct = [read(records[str(h)],36,h)[1] for h in range(36)]
        rows = []
        for h in range(9):
            vals = [[entry for channel in r for entry in channel] for r in direct[h::9]]
            rows.append([tuple(sum(s)*10**12/4 for s in zip(*col)) for col in zip(*vals)])
        certify_covariance(rows,(F(823,1000),F(901,1000))[i],F(9,1000))
        triple = ((0,1,3),(0,2,6))[i]
        certify_triangle([rows[h] for h in triple],F(0))
        print('heavy',run['seed'],'full rank and transverse fixed-action zero')


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for name in ('replay_bond.py','replay_periods.py','replay_mass_curve.py',
                     'replay_center_root.py','replay_complete_curve.py',
                     'complete_cold36.xz','complete_hot36.xz','complete_cold39.xz','center_field36.txt'):
            data = subprocess.check_output(['git','show',f'{REVISION}:{PACKET}/{name}'],cwd=HERE)
            (directory/name).write_bytes(data)
        sys.path.insert(0,str(directory))
        cap(directory)
    heavy()
