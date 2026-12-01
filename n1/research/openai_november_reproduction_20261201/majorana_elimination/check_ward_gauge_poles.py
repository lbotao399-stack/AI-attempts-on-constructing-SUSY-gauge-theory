"""Replay the fixed-mass pulse pole and the two-field 36-origin comparison."""
import argparse
from fractions import Fraction
from hashlib import sha256
import lzma
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from check_matched_seams import endpoint, signed_mass
from check_winding_origins import determinant

revision = "375d6163f41b28920b69e719b300b5aaa38eb3a5"
archive_dir = "n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period"
archives = {
    "ward_running_pilot.xz": "2d47fb7d7d4fe9a9e22106f681139b9368b9463e1c63736a7a6fccf77a4c6e71",
    "ward_running_orbit.xz": "42fbf3d7b162c573b2d056ff7bbe371db9b9dcf72bed013a3241718a84b23620",
}


def check_pulse(n, mass):
    a = Fraction(5, 2) + mass
    c = (a*a + Fraction(7, 4))/(2*a)
    # Solve the scalar AP resolvent through J_N=-J_0. Propagate the
    # coefficient of J_0 and the inhomogeneous part independently.
    coeff = [Fraction(1), c]
    shift = [Fraction(0), -1/(2*a)]
    for _ in range(1, n):
        coeff.append(2*c*coeff[-1] - coeff[-2])
        shift.append(2*c*shift[-1] - shift[-2])
    initial = -shift[n]/(1+coeff[n])
    j = [k*initial + r for k, r in zip(coeff, shift)]
    assert j[n] == -j[0] and 2*a*(c*j[0]-j[1]) == 1
    t = n//3
    v = {i: j[i-1]-j[i+1] for i in (t-1, t, t+1)}
    d = 2*(a-c)
    y2 = 4*(c*c-1)
    assert d > 0 and y2-d*d == 3

    def root(x):
        return ((v[t]*v[t+1] + x*j[t]*j[t+1]) /
                (v[t]*v[t-1] + x*j[t]*j[t-1]))

    first, second = root(y2), root(d*d)
    assert 0 < first < second < 1
    pulse = [Fraction(0)]*n
    pulse[0] = pulse[t+2] = 1
    pulse[t-2] = second
    electric = [(Fraction(value)+pulse[i-1])/2 for i, value in enumerate(pulse)]
    corr = [sum(value*electric[(i+u) % n] for i, value in enumerate(electric))/n
            for u in (t-1, t, t+1)]
    assert corr == [second/(4*n), 0, Fraction(1, 4*n)]
    # Rows in units of epsilon squared, with the original s=1/2.
    chi = (d*j[t], v[t])
    magnetic = (-y2*j[t]/2, -d*v[t]/2)
    mixing = (corr[0]*v[t-1]/2-corr[2]*v[t+1]/2,
              d*(corr[2]*j[t+1]-corr[0]*j[t-1])/2)
    slope = -(v[t]*v[t-1]+d*d*j[t]*j[t-1])/(8*n)
    assert chi[0]*mixing[1]-chi[1]*mixing[0] == 0
    assert mixing[0]*magnetic[1]-mixing[1]*magnetic[0] < 0 and slope < 0


def fetch_rows(source_dir):
    records = {}
    expected_mass = signed_mass(36, 1)
    for name, digest in archives.items():
        if source_dir is None:
            data = subprocess.check_output(
                ["git", "show", f"{revision}:{archive_dir}/{name}"], cwd=here)
        else:
            data = (source_dir / name).read_bytes()
        assert sha256(data).hexdigest() == digest
        key = None
        for line in lzma.decompress(data).decode().splitlines():
            fields = line.split()
            if not fields:
                continue
            if fields[0] == "running_field":
                n, seed, hot, sweeps, origin = map(int, fields[1:6])
                lo, hi, floor = map(endpoint, fields[6:])
                key = None
                if n == 36 and lo > 0:
                    assert seed == 30003600+hot and sweeps == 48
                    assert lo <= expected_mass[0] <= expected_mass[1] <= hi < floor
                    key = (hot, origin)
                    assert key not in records
                    records[key] = []
            elif fields[0] == "cert_row" and key is not None:
                assert int(fields[1]) == len(records[key])
                a, b, c, d = map(endpoint, fields[2:])
                assert a <= b and c <= d
                records[key].append(((a, b), (c, d)))
    assert set(records) == {(h, i) for h in range(2) for i in range(36)}
    assert all(len(rows) == 3 for rows in records.values())
    return records


def check_mixture(records):
    means = [[[[sum(records[h, o][i][k][e] for o in range(36))/36
                for e in range(2)] for k in range(2)] for i in range(3)] for h in range(2)]

    def enclose(left, right):
        hull = []
        for cold, hot in zip(*means):
            row = []
            for a, b in zip(cold, hot):
                row.append((min((1-t)*a[0]+t*b[0] for t in (left, right)),
                            max((1-t)*a[1]+t*b[1] for t in (left, right))))
            hull.append(row)
        chi, mixing, current = hull
        return determinant(mixing, current), determinant(chi, mixing)

    for index, cell in enumerate((623, 613)):
        left, right = Fraction(cell, 1024), Fraction(cell+1, 1024)
        assert enclose(0, 0)[index][0] > 0 and enclose(1, 1)[index][1] < 0
        assert enclose(left, left)[index][0] > 0 and enclose(right, right)[index][1] < 0
    lo, hi = enclose(Fraction(613, 1024), Fraction(614, 1024))[0]
    assert 23291 < lo*10**18 <= hi*10**18 < 29031


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-dir", type=Path, help="directory containing the two pinned archives")
    args = parser.parse_args()
    for size in (36, 39, 45, 48):
        for mass in (Fraction(-9, 10), Fraction(-1, 20), Fraction(-1, 2592), 0, Fraction(1, 2592), Fraction(1, 2), 1):
            check_pulse(size, mass)
    check_mixture(fetch_rows(args.source_dir))
    print("28 exact pulse poles; full-orbit roots in distinct cells 613 and 623 of 1024.")
