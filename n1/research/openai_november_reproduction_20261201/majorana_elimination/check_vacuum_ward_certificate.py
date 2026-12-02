"""Verify the physical vacuum and marked coefficients from all radial Gauss shards."""
from fractions import Fraction
import hashlib
import json
from math import comb
from pathlib import Path
import subprocess
import sys

from mpmath import iv


base = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def toron_shift():
    # H_n-log n-1/(2n) < gamma < H_n-log n-1/(2(n+1)).
    iv.dps = 38
    n = 16384
    harmonic = sum(iv.mpf(1) / k for k in range(1, n + 1))
    base_value = harmonic - iv.log(2*n) - 4
    lower = '-4.11593152'
    upper = '-4.11593151'
    assert iv.mpf(lower) < base_value - iv.mpf(1)/(2*n)
    assert base_value - iv.mpf(1)/(2*(n+1)) < iv.mpf(upper)
    return Fraction(lower), Fraction(upper)


def check():
    certificate = json.loads((base/'vacuum_ward_certificate.json').read_text())
    for name, expected in certificate['sha256'].items():
        assert digest((base/name).read_bytes()) == expected, name
    run = certificate['run']
    order, cutoff = run['order'], run['momentum_cutoff']
    assert order == 64 and cutoff == 8
    generated = subprocess.check_output(
        [sys.executable, '-I', '-B', str(base/'gauss_nodes.py'), str(order)])
    assert digest(generated) == certificate['node_sha256']
    rows = run['rows']
    assert len(rows) == order
    owners = run['slurm_rows_sha256']
    assert len(owners) == 8 and len({job for job, _ in owners}) == len(owners)
    for group, (_, expected) in enumerate(owners):
        raw = '\n'.join(rows[8*group:8*(group+1)]) + '\n'
        assert digest(raw.encode()) == expected
    totals = [Fraction(0) for _ in range(4)]
    for shard, row in enumerate(rows):
        ident, parts, count, *bounds = row.split()
        assert [int(ident), int(parts), int(count)] == [shard, order, 4*comb(order+2, 3)]
        endpoints = [Fraction(float.fromhex(x)) for x in bounds]
        assert len(endpoints) == 4 and endpoints[0] <= endpoints[1] and endpoints[2] <= endpoints[3]
        totals = [a+b for a, b in zip(totals, endpoints)]
    error = Fraction(64*10**29, 2**(2*order))
    toron_lo, toron_hi = toron_shift()
    for start, field in [(0, 'certified_vacuum'), (2, 'certified_marked')]:
        lower, upper = map(Fraction, certificate[field])
        assert lower < totals[start] - error + toron_lo
        assert totals[start+1] + error + toron_hi < upper
        print(field, *certificate[field])
    subprocess.run([sys.executable, '-I', '-B', str(base/'check_limiting_ward_certificate.py')], check=True)
    first = json.loads((base/'limiting_ward_certificate.json').read_text())
    a, b = map(Fraction, first['certified_interval'])
    c, d = map(Fraction, certificate['certified_marked'])
    lower, upper = map(Fraction, certificate['second_coefficient'])
    assert a > 0 and c > 0 and lower < -b*d <= -a*c < upper < 0
    print('second coefficient', *certificate['second_coefficient'])


if __name__ == '__main__':
    check()
