"""Replay the electric compatibility and singular-calibration intervals at period 48."""
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import ceil, factorial, floor
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from check_winding_origins import add, determinant, difference, half, times

source_commit = '7b4b52cf6309354e63489009bdc02486cfc42303'
source_folder = 'n1/research/october_ym_majorana_20261124/wilson/averaged_gap'
source_files = {
    'replay_adjoint_time_orbit.py': 'e29d88fbf6fe17b67499b2efa7c49ce2f9e96822953b764da843188a1cf51985',
    'check_folded_plane_pilots.py': 'aa6d4360740600499d7c35e622ab657d431094090a8608681bef042927e65347',
    'ward_adjoint48.xz': 'd3b48e78d2a012382c95ac455ba7d98fffa9304deee722bb5f96f34fbf02ff7f',
}


def read_orbits(directory):
    for name, digest in source_files.items():
        assert sha256((directory/name).read_bytes()).hexdigest() == digest
    sys.path.insert(0, str(directory))
    from replay_adjoint_time_orbit import load, average
    data = load(directory/'ward_adjoint48.xz')
    result = {}
    for hot, sign in product((0, 1), (-1, 1)):
        result[hot, sign], overlaps = average(data, hot, sign)
        assert overlaps == 432
    return result


def readings(planes, sources):
    spin_rows = {}
    for spin in (-1, 1):
        def cell(shift, sink):
            values = [planes[shift, spin, sink, source] for source in sources]
            return tuple(map(sum, zip(*values, strict=True)))
        electric = difference(cell(1, 'E'), cell(-1, 'E'))
        magnetic = difference(cell(1, 'B'), cell(-1, 'B'))
        spin_rows[spin] = add(cell(0, 'E'), cell(0, 'B')), electric, difference(magnetic, electric)
    plus, minus = spin_rows[1], spin_rows[-1]
    output = [(difference(plus[0], minus[0]), add(plus[0], minus[0]))]
    for i in (1, 2):
        output.append((half(add(plus[i], minus[i])), half(difference(plus[i], minus[i]))))
    return output


def bounds(orbits, sign, left, right):
    cold, hot = orbits[0, sign], orbits[1, sign]
    planes = {}
    for key in cold:
        # The true plane is affine in the same mixing weight at every lag.
        lower, upper = zip(*(tuple((1-w)*a+w*b for a,b in zip(cold[key], hot[key], strict=True))
                            for w in (left, right)), strict=True)
        planes[key] = min(lower), max(upper)
    c, tau, s = readings(planes, 'EB')
    delta = determinant(c, tau)
    mass = determinant(tau, s)
    mixing = determinant(s, c)
    determinants = []
    sizes = []
    for electric_c, electric_tau, electric_s in zip(*readings(planes, 'E'), strict=True):
        determinants.append(add(times(delta, electric_s),
                                add(times(mass, electric_c), times(mixing, electric_tau))))
        minors = (delta, determinant((c[0], electric_c), (tau[0], electric_tau)),
                 determinant((c[1], electric_c), (tau[1], electric_tau)))
        sizes.append(sum(max(abs(lo), abs(hi)) for lo, hi in minors))
    return delta, determinants[1], determinants[0], max(sizes)


def verify(orbits):
    for sign in (-1, 1):
        def point(percent):
            w = Fraction(percent, 100)
            return bounds(orbits, sign, w, w)
        def band(i, j, axis):
            cells = [bounds(orbits, sign, Fraction(k,10000), Fraction(k+1,10000))[axis]
                     for k in range(100*i, 100*j)]
            return min(x[0] for x in cells), max(x[1] for x in cells)
        multiplier = 10**19
        assert band(15, 17, 0)[0] * multiplier > 4800
        assert point(15)[1][1] * 10**29 < -40000
        assert point(17)[1][0] * 10**29 > 65000
        assert point(19)[0][0] * multiplier > 1100
        assert point(20)[0][1] * multiplier < -780
        assert band(15, 17, 2)[0] * 10**29 > 490000
        assert band(19, 20, 2)[0] * 10**29 > 20000
        cells = [bounds(orbits, sign, Fraction(k, 2000), Fraction(k+1, 2000)) for k in range(2000)]
        uniform = min(max(max(x[0], -x[1], 0) for x in cell[1:3]) for cell in cells)
        maximum = max(cell[3] for cell in cells)
        print(sign, 'global lower bound times 10^29', floor(uniform*10**29),
              'cofactor sum upper bound times 10^19', ceil(maximum*10**19))
        assert uniform*10**29 > 185000 and maximum*10**19 < 1060000
        assert uniform/maximum > Fraction(17, 10**12)
        residual = min(max(max(x[0], -x[1], 0) for x in cell[1:3])/cell[3] for cell in cells)
        print(sign, 'joint cell residual floor times 10^12', floor(residual*10**12))
        assert residual > Fraction(1960 if sign < 0 else 2158, 10**12)
        cofactor = band(19, 20, 1)
        assert cofactor[0]*10**29 > 150000
        print(sign, 'cofactor times 10^29 on [19/100,1/5]',
              floor(cofactor[0]*10**29), ceil(cofactor[1]*10**29))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    moment = Fraction(1)
    for degree in range(65):
        assert moment == Fraction(factorial(2*degree+2), 4**degree*factorial(degree+1)*factorial(degree+2))
        following = moment * Fraction(2*degree+3, 2*degree+6)
        assert 4*(1-following/moment) == Fraction(6, degree+3)
        if degree:
            # Tilting a coordinate derivative reduces its beta exponent by one.
            inverse_x_mean = Fraction(2*degree+4, 2*degree+1)
            energy = degree**2 * (inverse_x_mean-1) / 4
            assert energy == Fraction(3*degree**2, 4*(2*degree+1))
        moment = following
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-dir', type=Path)
    args = parser.parse_args()
    if args.source_dir:
        verify(read_orbits(args.source_dir.resolve()))
    else:
        with TemporaryDirectory() as folder:
            directory = Path(folder)
            for name in source_files:
                blob = subprocess.check_output(['git', 'show', f'{source_commit}:{source_folder}/{name}'], cwd=here)
                (directory/name).write_bytes(blob)
            verify(read_orbits(directory))
