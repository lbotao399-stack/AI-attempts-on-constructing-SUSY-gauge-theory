"""Replay the matched signed-mass endpoint readings on each recorded period."""
from fractions import Fraction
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
from check_rhmc_ward_multiperiod import decimal_bounds


def read_field(run):
    raw = run['raw'].encode()
    assert sha256(raw).hexdigest() == run['sha256']
    n, chain = run['period'], run['chain']
    assert run['side'] in ('minus', 'plus')
    even = n % 2 == 0
    trajectories = 4 if even else 2
    sign = -1 if run['side'] == 'minus' else 1
    mass = Fraction(sign, 2592)
    start, checkpoint, *origins = map(json.loads, raw.splitlines())
    if 'mass' in start:
        assert Fraction(start.pop('mass')) == mass
    else:
        assert (n, sign) == (42, -1)
    assert start['period'] == n and start['hot'] == chain % 2
    assert start['sweeps'] == (96 if start['hot'] else 48)
    initial_seed = {39: 1739101, 42: 200753+256*42+200000, 45: 1845101}[n]
    assert start['seed'] == initial_seed+256*chain
    target_name = str(n)+'x'+str(n)+'x'+str(n)+'x'+str(n)+'nc2rADJnf1'
    assert target_name in checkpoint['configuration']
    assert checkpoint['batch'] == 0 and checkpoint['configuration'].endswith('n'+str(trajectories))
    digest = checkpoint['sha256']
    assert len(digest) == 64 and int(digest, 16) > 0
    loglines = checkpoint['diagnostics']
    macros, = [s for s in loglines if 'MACROS=' in s]
    assert ('-DUPDATE_EO' in macros) == even
    assert all(t in macros for t in ('BC_T_ANTIPERIODIC','BC_X_PERIODIC','BC_Y_PERIODIC',
                                     'BC_Z_PERIODIC','REPR_ADJOINT'))
    assert any('type = gauge, beta = '+format(4*log(n),'.6f') in s for s in loglines)
    sea, = [s for s in loglines if 'type = rhmc, mass = ' in s]
    assert sea.split('mass = ')[1].split(',')[0] == format(float(mass),'.6f')
    accept = sum('Configuration accepted.' in s for s in loglines)
    assert accept+sum('Configuration rejected.' in s for s in loglines) == trajectories
    available = (3, 1)[chain] if n == 45 and sign > 0 else 4
    assert len(origins) == available
    assert [r['origin'] for r in origins] == [0,n//4,n//2,3*n//4][:available]
    for r in origins:
        assert (r['configuration'],r['batch'],r['sha256']) == (checkpoint['configuration'],0,digest)
        lines = [line.split() for line in r['ward'].splitlines()]
        for tag, count in (('row', 3), ('solve', 4)):
            marked = [line for line in lines if line[0] == tag]
            assert [int(line[2]) for line in marked] == list(range(count))
            assert all(float(line[1]) == float(mass) for line in marked)
        residuals = [line for line in lines if line[0] == 'cert_residual']
        assert [int(line[1]) for line in residuals] == list(range(4))
        assert all(0 <= float.fromhex(line[2]) < 1e-14 for line in residuals)
    certified = [read_rows(r, n, Fraction(1,100)) for r in origins]
    # Only origin zero is present in all four period-45 field records.
    rows = mean_rows(certified[:1] if n == 45 else certified)
    return start, digest, accept, rows, certified[0]


def replay():
    archive = (here/'rhmc_ward_matched_periods.json.xz').read_bytes()
    assert sha256(archive).hexdigest() == '1d8af6ce3be287ef0b754df64b576556fc241d1cf41948179405addd995aa128'
    runs = json.loads(lzma.decompress(archive))
    assert len(set(r['slurm_name'] for r in runs)) == len(runs)
    period_counts = {39: 4, 42: 6, 45: 2}
    assert len(runs) == 2*sum(period_counts.values())
    result = {}
    all_fields = set()
    for n, count in period_counts.items():
        banks = []
        for side in ('minus','plus'):
            chosen = [r for r in runs if r['period'] == n and r['side'] == side]
            assert [r['chain'] for r in chosen] == list(range(count))
            banks.append([read_field(r) for r in chosen])
        assert [r[0] for r in banks[0]] == [r[0] for r in banks[1]]
        digests = {r[1] for bank in banks for r in bank}
        assert len(digests) == 2*count and digests.isdisjoint(all_fields)
        all_fields.update(digests)
        entries = [aggregate([r[3] for r in bank]) for bank in banks]
        result[n] = {
            'accepted':[sum(r[2] for r in bank) for bank in banks],
            'numerators':[decimal_bounds(e[0],10**18) for e in entries],
            'denominators':[decimal_bounds(e[1],10**18) for e in entries],
            'ratios':[decimal_bounds(e[2],10**8) for e in entries],
            'secant':decimal_bounds(secant(entries[0][2],entries[1][2]),10**5),
        }
        origin_zero = [aggregate([r[4] for r in bank])[2] for bank in banks]
        result[n]['origin_zero_secant'] = decimal_bounds(secant(*origin_zero), 10**5)
        if count > 2:
            deletion = []
            for i in range(count):
                reduced = [aggregate([r[3] for j, r in enumerate(bank) if i != j]) for bank in banks]
                deletion.append(decimal_bounds(secant(reduced[0][2], reduced[1][2]),10**5))
            result[n]['delete_one'] = deletion
        if n == 39:
            prefixes = []
            for size in (2, 3):
                lo, hi = [aggregate([r[3] for r in bank[:size]])[2] for bank in banks]
                prefixes.append(decimal_bounds(secant(lo, hi), 10**5))
            assert prefixes == [(-6246, -2064), (-86283, -74595)]
            print('period 39, first two and three seeds', prefixes)
        print(n, result[n])
    assert result[39]['secant'] == (108634,112602)
    assert result[39]['delete_one'] == [(97605,99271),(53281,58285),(113550,116331),(-86283,-74595)]
    assert all(left > 0 for left, _ in result[42]['delete_one'])
    assert result[42]['secant'] == (67558,84363)
    assert result[39]['origin_zero_secant'] == (186025,188435)
    assert result[42]['origin_zero_secant'] == (52269,74059)
    assert result[45]['secant'] == result[45]['origin_zero_secant'] == (6845469,7012432)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    replay()
