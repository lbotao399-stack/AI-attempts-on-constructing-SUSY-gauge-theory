"""Verify the rank-one Ward mixture on three trajectory-48 fields at period 36.

The receipt contains solver certificates on finite stored configurations. The
bounds below include the link-ball perturbation and all real masses in the cap.
"""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
import lzma
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_conditional_ward_envelope import PACKET, REVISION
from check_rhmc_ward_first_batches import determinant, mean, read_rows
from check_rhmc_ward_multiperiod import decimal_bounds

SEEDS = (0, 2, 4)
JOBS = {0: 6079412, 2: 6079413, 4: 6079876}
FIELD_DIGESTS = {
    0: '6ae0a1c87b93d06849b1e776161bb03c182dfe29a43e1bfee3071f3a281c0477',
    2: '75cf3c7d47bd4ac9fe56edc896a70d21a866cea4821ea119ce737857a78c3be0',
    4: 'bee4b93dfe8f33382769f5f025a1ec3d47d58beef1429f626ce239aecb4611ed',
}
# Four spin contractions, original source/sink norm bounds 12 and shifts 48 eta.
ETA = F(1, 2**90)
ROW_PAD = 4 * ETA * (2 * 48 * 12 * 106 + 12**2 * 8 * 106**2)


def load_record(run, parse_curve, evaluate):
    i = run['chain']
    assert run['job'] == JOBS[i]
    for name in ('lower', 'curve'):
        assert sha256(run[name].encode()).hexdigest() == run[name + '_sha256']
    init, checkpoint, *origins = map(json.loads, run['lower'].splitlines())
    assert (init['period'], init['seed'], init['hot']) == (36, 200753 + 256*(36+i), 0)
    assert checkpoint['batch'] == 11 and checkpoint['configuration'].endswith('n48')
    assert checkpoint['sha256'] == FIELD_DIGESTS[i]
    assert any('type = rhmc, mass = -0.000386' in s for s in checkpoint['diagnostics'])
    curves, markers = [], []
    for origin, old, new in zip((0, 9, 18, 27), origins, map(json.loads, run['curve'].splitlines()), strict=True):
        for row in (old, new):
            assert (row['batch'], row['origin'], row['sha256']) == (11, origin, checkpoint['sha256'])
        assert (new['chain'], new['seed']) == (i, init['seed'])
        converted, gap, *terms = new['ward'].splitlines()
        assert converted.split()[:3] == ['converted', '36', str(origin)]
        assert gap == old['ward'].splitlines()[1] and gap.split()[0] == 'spatial_floor'
        assert F(float.fromhex(gap.split()[1])) > F(1,100)
        assert sum(s.startswith('mass_term ') for s in terms) == 24
        assert sum(s.startswith('mass_sink ') for s in terms) == 4
        header = f"curve 36 {init['seed']} 0 48 {origin} {gap.split()[1]}"
        _, curve = parse_curve(('\n'.join([header] + terms)).encode())
        assert len(curve[0]) == 6
        direct = [v for channel in read_rows(old, 36, F(1,100)) for v in channel]
        for (a,b), (c,d) in zip(direct, evaluate(curve, (-F(1), -F(1))), strict=True):
            assert max(a,c) <= min(b,d)
        curves.append(curve)
        markers.append(direct[0])
    # Average the polynomial coefficients and the positive error bounds before
    # Horner evaluation, since all four origins are evaluated at the same mass.
    coefficients = [[mean([curve[0][j][k] for curve in curves]) for k in range(6)] for j in range(6)]
    errors = [tuple(sum(curve[index][k] for curve in curves)/4 for k in range(3)) for index in (1,2)]
    return (coefficients, *errors), markers, checkpoint['sha256']


def mass_cap_table(curves, evaluate):
    pairs = tuple(combinations_with_replacement(SEEDS, 2))
    samples = {pair: [] for pair in pairs}
    for j in range(64):
        cell = F(j,32)-1, F(j+1,32)-1
        rows = {}
        for i in SEEDS:
            rows[i] = [(a-ROW_PAD,b+ROW_PAD) for a,b in evaluate(curves[i],cell)]
            assert rows[i][2][1] + rows[i][3][1] < -F(1,5_000_000)
        for i,jj in pairs:
            a,b = rows[i], rows[jj]
            samples[i,jj].append([
                mean([determinant(a[k:k+2], b[l:l+2]), determinant(b[k:k+2], a[l:l+2])])
                for k,l in ((2,4),(0,2))])
    table = {}
    for pair, cells in samples.items():
        table[pair] = [decimal_bounds((min(a for a,b in col), max(b for a,b in col)),10**18)
                       for col in zip(*cells,strict=True)]
    return table


def weights(x, y):
    return x, 1-x-y, y


def face_bound(matrix, u, v):
    # Pure endpoints and the mixed term are the three quadratic Bernstein controls.
    def control(a, b, side):
        return sum(a[i]*b[j]*matrix[i][j][side] for i in range(3) for j in range(3))
    edges = ((u,u), (u,v), (v,v))
    return decimal_bounds((min(control(a,b,0) for a,b in edges),
                           max(control(a,b,1) for a,b in edges)), 1)


def rectangle(table):
    left,right,bottom,top = F(35,100),F(40,100),F(42,100),F(435,1000)
    corners = [weights(x,y) for x in (left,right) for y in (bottom,top)]
    ll,ul,lr,ur = corners
    matrices = {}
    for factor in (-2,4):
        matrix = []
        for i in SEEDS:
            row = []
            for j in SEEDS:
                p,d = table[tuple(sorted((i,j)))]
                row.append(tuple(d[k]+factor*p[k if factor>0 else 1-k] for k in (0,1)))
            matrix.append(row)
        matrices[factor] = matrix
    bounds = [face_bound(matrices[k],u,v)
              for k,u,v in ((-2,ll,ul),(-2,lr,ur),(4,ll,lr),(4,ul,ur))]
    assert bounds[0][1] < 0 < bounds[1][0] and bounds[2][1] < 0 < bounds[3][0]
    assert max(bounds[0][1],bounds[2][1]) < -20000 and min(bounds[1][0],bounds[3][0]) > 20000
    print('face enclosures, left/right/bottom/top, in units 1e-18:', bounds)
    jacobian = []
    for matrix in matrices.values():
        row = []
        for axis in (0,2):
            entries = [[2*sum(w[j]*(matrix[axis][j][k]-matrix[1][j][1-k]) for j in range(3))
                        for k in (0,1)] for w in corners]
            row.append(decimal_bounds((min(z[0] for z in entries), max(z[1] for z in entries)), 1))
        jacobian.append(row)
    assert jacobian[0][0][0] > max(map(abs,jacobian[0][1]))
    assert jacobian[1][1][0] > max(map(abs,jacobian[1][0]))
    print('fixed-component weight Jacobian, in units 1e-18:', jacobian)


def main():
    previous = json.loads(lzma.decompress((HERE/'rhmc_ward_valence_curve.json.xz').read_bytes()))
    fifth = json.loads(lzma.decompress((HERE/'rhmc_ward_rank_one_field.json.xz').read_bytes()))
    runs = {r['chain']: r for r in previous if r['chain'] in (0,2)}
    assert set(runs) == {0,2} and fifth['chain'] == 4
    runs[4] = fifth
    with TemporaryDirectory() as folder:
        for name in ('replay_bond.py','replay_periods.py','replay_mass_curve.py'):
            source = subprocess.check_output(['git','show',f'{REVISION}:{PACKET}/{name}'], cwd=HERE)
            (Path(folder)/name).write_bytes(source)
        sys.path.insert(0, folder)
        from replay_mass_curve import evaluate, parse_curve
        curves, markers, digests = {}, [], set()
        for i in SEEDS:
            curves[i], component_markers, digest = load_record(runs[i],parse_curve,evaluate)
            markers.extend(component_markers)
            digests.add(digest)
        assert len(digests) == 3 and len(markers) == 12
        gap = min(max(a-d,c-b) for (a,b),(c,d) in combinations(markers,2))
        assert gap > F(61499,10**12) + 2*ROW_PAD
        table = mass_cap_table(curves, evaluate)
    for pair, value in table.items():
        print(pair, 'numerator and denominator, in units 1e-18:', value)
    rectangle(table)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    main()
