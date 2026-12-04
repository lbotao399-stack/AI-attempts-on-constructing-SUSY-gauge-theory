"""Verify the period-36 current bounds on the whole physical bare-mass interval."""
from fractions import Fraction
from hashlib import sha256

from check_rhmc_ward_first_batches import mean
from check_ward_centered_matrix_slopes import calibration, sign_bound
from check_ward_mass_planes import cap_bounds, mass_nodes
from check_ward_neighbor_squares import square_coefficients
from check_ward_projected_tests import clock_square, distance_bounds, symmetry_and_diagonals
from check_ward_thermal_planes import load, read_planes, read_receipt


def mass_bank():
    nodes = (-4, -3, -2, 0, 2, 3, 4)
    package = load('ward_mass_bank36.json.xz')
    assert sha256(package['launcher'].encode()).hexdigest() == (
        '91f97d3a7f274e5589e8352fc8775555c46382dd1a10c93677e2a8b74aceea68')
    records = package['jobs']
    starts = load('rhmc_ward_continued_fields.json.xz')['starts']
    pilot = load('ward_thermal_planes36.json.xz')
    special, special_gap = mass_nodes()
    jobs = set()
    fields = []
    for chain in range(8):
        header, *refs = read_receipt(starts[f'b08-abs02-36-{chain}'])
        digest = header['sha256']
        initial = read_receipt(pilot[f'b08-diagonal03-36-{chain}-0'])
        assert [r['origin'] for r in refs] == [r['origin'] for r in initial] == [0, 9, 18, 27]
        origins, floors = [], []
        for ref, base in zip(refs, initial, strict=True):
            h = base['origin']
            assert ref['sha256'] == base['field_sha256'] == digest
            if (chain, h) == (3, 27):
                origins.append({j: special[j] for j in nodes})
                floors.append(special_gap)
                continue
            record = records[f'b08-capplanes03-36-{chain}-{h}']
            assert record['exit'] == '0' and record['account'].startswith('COMPLETED|7|')
            assert record['job'] not in jobs
            jobs.add(record['job'])
            rows = read_receipt(record)
            assert [r['numerator'] for r in rows] == list(nodes[1:])
            raw = {-4: base['ward']}
            for r in rows:
                assert (r['origin'], r['denominator'], r['field_sha256']) == (h, 10368, digest)
                raw[r['numerator']] = r['ward']
            gap, = {Fraction(float.fromhex(line.split()[1])) for text in raw.values()
                    for line in text.splitlines() if line.startswith('spatial_floor ')}
            assert gap > Fraction(1, 100)
            floors.append(gap)
            origins.append({j: read_planes(raw[j], h, mass=Fraction(j, 10368)) for j in nodes})
        means = {j: {key: mean([origin[j][key] for origin in origins])
                     for key in origins[0][j]} for j in nodes}
        fields.append((means, min(floors)))
    assert len(jobs) == len(records) == 31
    return fields


def verify():
    bank = mass_bank()
    raw = symmetry_and_diagonals([(-1, -1, 'E'), (0, -1, 'E')])
    squares = [clock_square(lag, spin, i, j) for lag, spin, i, j in
               ((0, 1, 8, -5), (1, 1, 3, -1), (0, -1, 3, 8),
                (0, -1, 8, 7), (1, -1, 1, -5))]
    squares.extend(square_coefficients(-1, vector)
                   for vector in ((0, 2, 1, -5), (0, 6, 1, -5), (3, -6, -1, 5)))
    signs, raw_lower, symmetric_lower = [], [], []
    for left in range(-4, 4):
        fields = [{key: cap_bounds(table, gap, lambda row: row[key], (left,))
                   for key in table[-4]} for table, gap in bank]
        centers, mixing, _ = calibration(fields, [(1, 8), (4, 11), (6, 5)], Fraction(1, 2*10**9))
        signs.append(sign_bound(centers, mixing, (4, -3), Fraction(5, 4)))
        raw_lower.append(distance_bounds(fields, raw, equalities=6)[0])
        symmetric_lower.append(distance_bounds(fields, squares, componentwise=True)[0])
    bounds = (min(s[0] for s in signs), *(max(s[i] for s in signs) for i in (1, 2, 3)))
    assert bounds == (884941, 1009360, -3151722, -3129)
    assert raw_lower == [17630, 17758, 17690, 17654, 17616, 17579, 17567, 17399]
    assert symmetric_lower == [8778, 9038, 8995, 9001, 9009, 9015, 9067, 8870]
    print('Whole mass interval: delta lower, upper; nP upper (10^18); nP/delta upper (10^3)', *bounds)
    print('Whole mass interval: raw and symmetric affine distance floors (10^12)',
          min(raw_lower), min(symmetric_lower))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    verify()
