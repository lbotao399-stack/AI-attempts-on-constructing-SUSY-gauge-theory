"""Verify the mass-cap Ward enclosures for the eight final period-36 RHMC fields."""
from fractions import Fraction as F
from hashlib import sha256
import json
import lzma
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_rhmc_ward_valence_curve import PACKET, REVISION, decimal_bounds, load_fields, mean, read_rows, ward
from check_rhmc_ward_rank_one import load_record

EXTRA_JOBS = {
    5: (6079877, '8f36dfaacde0856ba6d7d3793e5f838928cf2be7c2b2f8a2a62a6780fdcf8495'),
    6: (6079878, '27f0222265b857df16530be2be05504318cb6a1c06af38d4596ae9e5c3c296b3'),
    7: (6079880, '6815be17d2c921b806287c6d9c7cbbe30dec2787c28fb70467ada60f08184cfd'),
}


def average_curves(curves):
    # The mass is common to all summands. Average before interval Horner evaluation.
    count = len(curves)
    coeff = [[mean([c[0][j][k] for c in curves]) for k in range(6)] for j in range(6)]
    errors = [tuple(sum(c[q][k] for c in curves)/count for k in range(3)) for q in (1,2)]
    return coeff, *errors


def extra_field(run, parse_curve, evaluate):
    i = run['chain']
    job, digest = EXTRA_JOBS[i]
    assert run['job'] == job
    for kind in ('curve','lower'):
        assert sha256(run[kind].encode()).hexdigest() == run[kind+'_sha256']
    init, checkpoint, *direct_rows = map(json.loads, run['lower'].splitlines())
    seed = 200753 + 256*(36+i)
    assert (init['seed'],init['period'],init['hot']) == (seed,36,i%2)
    assert checkpoint['batch'] == 11 and checkpoint['configuration'].endswith('n48')
    assert checkpoint['sha256'] == digest
    assert any('type = rhmc, mass = -0.000386' in line for line in checkpoint['diagnostics'])
    records = map(json.loads,run['curve'].splitlines())
    curves = []
    for origin, direct, row in zip((0,9,18,27), direct_rows, records, strict=True):
        assert row['chain'] == i and row['seed'] == seed
        for reading in (direct,row):
            assert (reading['origin'],reading['batch'],reading['sha256']) == (origin,11,digest)
        converted, gap, *terms = row['ward'].splitlines()
        assert converted.split()[:3] == ['converted','36',str(origin)]
        assert gap == direct['ward'].splitlines()[1] and gap.split()[0] == 'spatial_floor'
        assert F(float.fromhex(gap.split()[1])) > F(1,100)
        assert sum(x.startswith('mass_term ') for x in terms) == 24
        assert sum(x.startswith('mass_sink ') for x in terms) == 4
        header = f'curve 36 {seed} {i%2} 48 {origin} {gap.split()[1]}'
        _, curve = parse_curve(('\n'.join([header] + terms)).encode())
        assert len(curve[0]) == 6
        endpoint = [v for channel in read_rows(direct,36,F(1,100)) for v in channel]
        for (a,b),(c,d) in zip(endpoint,evaluate(curve,(-F(1),-F(1))),strict=True):
            assert max(a,c) <= min(b,d)
        curves.append(curve)
    return average_curves(curves)


def hull(curves, evaluate, **selection):
    cells = [(F(j,32)-1, F(j+1,32)-1) for j in range(64)]
    values = [ward(curves,cell,evaluate,**selection) for cell in cells]
    return [decimal_bounds((min(a for a,b in col),max(b for a,b in col)),scale)
            for col,scale in zip(zip(*values,strict=True),(10**18,10**18,10**8,10**5),strict=True)]


def unpack(name):
    return json.loads(lzma.decompress((HERE/name).read_bytes()))


def main():
    with TemporaryDirectory() as tmp:
        for name in ('replay_bond.py','replay_periods.py','replay_mass_curve.py'):
            raw = subprocess.check_output(['git','show',f'{REVISION}:{PACKET}/{name}'],cwd=HERE)
            (Path(tmp)/name).write_bytes(raw)
        sys.path.insert(0,tmp)
        from replay_mass_curve import evaluate, parse_curve
        first = load_fields(parse_curve,evaluate,unpack('rhmc_ward_valence_curve.json.xz'))
        fields = [average_curves(origins) for origins in first]
        fifth, _, _ = load_record(unpack('rhmc_ward_rank_one_field.json.xz'),parse_curve,evaluate)
        fields.append(fifth)
        extra = unpack('rhmc_ward_eight_valence_extra.json.xz')
        assert [r['chain'] for r in extra] == [5,6,7]
        fields.extend(extra_field(r,parse_curve,evaluate) for r in extra)

        distinct = hull(fields,evaluate)
        product = hull([average_curves(fields)],evaluate,single=0)
        print('distinct pairs:', distinct)
        print('independent uniform seeds:', product)
        for value in (distinct,product):
            assert value[0][1] < 0 and value[1][1] < 0 and value[2][0] > 0
            assert 0 < value[3][0] <= value[3][1] < 10**5
        for i in range(8):
            single = hull(fields,evaluate,single=i)
            deleted = hull(fields,evaluate,omit=i)
            print('seed',i,'single:',single,'omission derivative:',deleted[3])
            signs = [1 if a>0 else -1 if b<0 else 0 for a,b in single]
            assert signs[0] == (1 if i in (4,6) else -1)
            assert signs[1] == (1 if i == 4 else -1)
            assert signs[3] == (1 if i in (0,3,5) else -1)
            assert deleted[3][1] < 0 if i == 3 else deleted[3][0] > 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    main()
