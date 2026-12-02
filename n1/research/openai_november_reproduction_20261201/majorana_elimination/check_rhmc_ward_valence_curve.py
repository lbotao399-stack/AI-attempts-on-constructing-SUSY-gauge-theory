"""Enclose the complete valence-mass response on the four final lower-sea fields."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
import lzma
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from check_conditional_ward_envelope import REVISION, PACKET
from check_winding_origins import add, difference, times
from check_rhmc_ward_first_batches import determinant, mean, read_rows
from check_rhmc_ward_multiperiod import decimal_bounds
from check_rhmc_ward_matched_endpoints import interval_ratio


def load_fields(parse_curve, evaluate, data):
    output = []
    digests = set()
    for i,run in enumerate(data):
        assert run['chain']==i and run['job']==(6079412,6079415,6079413,6079414)[i]
        for name in ('curve','lower'):
            assert sha256(run[name].encode()).hexdigest()==run[name+'_sha256']
        init, checkpoint, *origins = [json.loads(line) for line in run['lower'].splitlines()]
        seed = 200753+256*(36+i)
        assert (init['seed'],init['hot'],init['period'])==(seed,i%2,36)
        assert checkpoint['batch']==11 and checkpoint['configuration'].endswith('n48')
        assert any('type = rhmc, mass = -0.000386' in s for s in checkpoint['diagnostics'])
        digest = checkpoint['sha256']
        assert digest not in digests
        digests.add(digest)
        curves = []
        for row, old, origin in zip(map(json.loads,run['curve'].splitlines()),origins,(0,9,18,27),strict=True):
            assert (row['chain'], row['seed'], row['batch'], row['origin'], row['sha256'])==(i,seed,11,origin,digest)
            assert (old['batch'],old['origin'],old['sha256'])==(11,origin,digest)
            converted,floor,*terms = row['ward'].splitlines()
            assert converted.split()[:3]==['converted','36',str(origin)]
            assert floor.split()[0]=='spatial_floor' and F(float.fromhex(floor.split()[1]))>F(1,100)
            assert len([s for s in terms if s.startswith('mass_sink ')])==4
            assert len([s for s in terms if s.startswith('mass_term ')])==24
            assert old['ward'].splitlines()[1] == floor
            header = f'curve 36 {seed} {i%2} 48 {origin} {floor.split()[1]}'
            _, curve = parse_curve(('\n'.join([header]+terms)).encode())
            assert len(curve[0])==6
            # Independent direct endpoint solves must intersect all six enclosures.
            direct = [val for ch in read_rows(old,36,F(1,100)) for val in ch]
            for (left,right),(x,y) in zip(evaluate(curve,(-F(1),-F(1))),direct,strict=True):
                assert max(left,x)<=min(right,y)
            curves.append(curve)
        output.append(curves)
    assert len(output)==4
    return output


def ward(curves, cell, average, *, omit=None, single=None):
    # Per-ball derivative includes the changing physical Pfaffian in the normalized law.
    eta = F(1,2**90)
    inverse = 106
    row_pad = 4*eta*(2*48*12*inverse+12**2*8*inverse**2)
    valence_pad = 4*eta*(2*48*12*inverse**2+12**2*16*inverse**3)
    sea_pad = 2*row_pad*(6*36**4*8*eta*inverse**2)
    pairs = []
    for chain, origins in enumerate(curves):
        if chain==omit or (single is not None and chain!=single):
            continue
        fields = []
        for derivative in (False,True):
            row = average(origins,cell,derivative)
            width = (valence_pad+sea_pad)/2592 if derivative else row_pad
            row = [(lo-width,hi+width) for lo,hi in row]
            fields.append([row[k:k+2] for k in (0,2,4)])
        pairs.append(fields)
    values = []
    for (a,da),(b,db) in (combinations(pairs,2) if single is None else [(pairs[0],pairs[0])]):
        cols = []
        for i,j in ((1,2),(0,1)):
            cols.append(mean([determinant(a[i],b[j]),determinant(b[i],a[j])]))
            cols.append(mean([add(determinant(da[i],b[j]),determinant(a[i],db[j])),
                              add(determinant(db[i],a[j]),determinant(b[i],da[j]))]))
        values.append(cols)
    p, dp, den, dd = (mean(v) for v in zip(*values,strict=True))
    ratio = interval_ratio(p,den)
    dr = interval_ratio(difference(times(dp,den),times(p,dd)),times(den,den))
    return p, den, ratio, tuple(2592*x for x in dr)


def main(source_dir):
    with TemporaryDirectory() as tmp:
        if source_dir is None:
            source_dir = Path(tmp)
            for name in ('replay_bond.py','replay_periods.py','replay_mass_curve.py'):
                (source_dir/name).write_bytes(subprocess.check_output(
                    ['git','show',f'{REVISION}:{PACKET}/{name}'],cwd=here))
        sys.path.insert(0,str(source_dir))
        from replay_mass_curve import parse_curve, average, evaluate
        pkg = json.loads(lzma.decompress((here/'rhmc_ward_valence_curve.json.xz').read_bytes()))
        curves = load_fields(parse_curve,evaluate,pkg)
        for omit in (None,0,1,2,3):
            reports = [ward(curves, (F(i,32)-1, F(i+1,32)-1),average,omit=omit) for i in range(64)]
            hulls = [(min(x[0] for x in col),max(x[1] for x in col)) for col in zip(*reports,strict=True)]
            print('omit',omit,[decimal_bounds(x,s) for x,s in zip(hulls,(10**18,10**18,10**8,10**5))])
        for single in range(4):
            reports = [ward(curves,(F(i,32)-1,F(i+1,32)-1),average,single=single) for i in range(64)]
            hulls = [(min(x[0] for x in col),max(x[1] for x in col)) for col in zip(*reports,strict=True)]
            print('single conditional law',single,[decimal_bounds(x,s) for x,s in zip(hulls,(10**18,10**18,10**8,10**5))])
        endpoints = (curves[1],curves[3])
        mixed = [ward(endpoints,(F(i,32)-1,F(i+1,32)-1),average) for i in range(64)]
        assert all(p[1]<0 and d[1]<0 for p,d,_,_ in mixed)
        print('conditional mixed pair 1,3',
              [decimal_bounds((min(x[0] for x in col),max(x[1] for x in col)),10**18)
               for col in list(zip(*mixed,strict=True))[:2]])
        for point in (-1,0,1):
            values=ward(curves,(F(point),F(point)),average)
            print('node',point,[decimal_bounds(x,s) for x,s in zip(values,(10**18,10**18,10**8,10**5))])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-dir',type=Path)
    main(parser.parse_args().source_dir)
