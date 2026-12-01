"""Strict exchange cancellation on published Ward bond fibers and full time orbits."""
import argparse
from base64 import b64decode
from fractions import Fraction as F
from hashlib import sha256
import lzma
from math import ceil, floor, isqrt
from pathlib import Path
import subprocess
import zlib


HERE = Path(__file__).resolve().parent
REVISION = '375d6163f41b28920b69e719b300b5aaa38eb3a5'
PACKET = 'n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period'
DIGESTS = {
    'temporal_bond_fibers.xz': '3def3df2a8c076c9170a68c9dd1360aa1792ce3181e390f7fcfc342067100478',
    'ward_running_pilot.xz': '2d47fb7d7d4fe9a9e22106f681139b9368b9463e1c63736a7a6fccf77a4c6e71',
    'ward_running_orbit.xz': '42fbf3d7b162c573b2d056ff7bbe371db9b9dcf72bed013a3241718a84b23620',
}


def read(name, source_dir):
    data = ((source_dir/name).read_bytes() if source_dir else
            subprocess.check_output(['git', 'show', f'{REVISION}:{PACKET}/{name}'], cwd=HERE))
    assert sha256(data).hexdigest() == DIGESTS[name]
    return lzma.decompress(data)


def dyadic(word):
    return F(float.fromhex(word))


def norm_upper(values):
    square = sum(v*v for v in values)
    scale = 1 << 90
    return F(isqrt(square.numerator * scale**2 // square.denominator) + 1, scale)


def tagged(lines):
    groups = {}
    for line in lines:
        tag, *values = line.split()
        groups.setdefault(tag, []).append(values)
    return groups


def indexed(data, tag, count, width):
    result = {}
    for i, *values in data[tag]:
        i = int(i)
        assert len(values) == width and i not in result
        result[i] = tuple(map(dyadic, values))
    assert set(result) == set(range(count))
    return result


def expand(row, error):
    assert len(row) == 4 and row[0] <= row[1] and row[2] <= row[3]
    return row[0]-error, row[1]+error, row[2]-error, row[3]+error


def bond_rows(source_dir):
    fields = {}
    for record in read('temporal_bond_fibers.xz', source_dir).splitlines():
        encoded, checksum = record.split()
        payload = zlib.decompress(b64decode(encoded, validate=True))
        assert zlib.crc32(payload) == int(checksum)
        prefix, *bodies = payload.decode().split('field ')
        assert not prefix.strip() and len(bodies) == 2
        for body in bodies:
            header, *lines = body.splitlines()
            n, seed, hot, sweeps = map(int, header.split()[:4])
            mass = F(1 if float(header.split()[4]) > 0 else -1, 2592)
            assert float(mass) == float(header.split()[4])
            assert hot in (0, 1) and n in (36, 39) and sweeps == 8
            assert seed == 16000320 + 2*int(n == 39) + hot
            data = tagged(lines)
            (gap,), = data['spatial_gap']
            (origin,), = data['time_origin']
            bond, = data['bond']
            assert int(bond[0]) == n*(seed % n**3) + n-2
            h = dyadic(gap) + mass
            eta = F(1, 2**75)
            assert h > F(1, 800) and h-8*eta > F(1, 801)
            columns = indexed(data, 'bond_column_error', 12, 1)
            error = norm_upper(v[0] for v in columns.values())
            local, = data['bond_local']
            source, = data['bond_source']
            assert len(local) == 2*12**2 and len(source) == 2*12*4
            # Frobenius norm of the reported complex compression dominates its
            # operator norm.  All decimal iterate entries round-trip binary64.
            bound = norm_upper(F(float(x)) for x in local) + error
            assert 2*bound < 1
            source = [F(float(x)) for x in source]
            residuals = indexed(data, 'cert_residual', 4, 1)
            sources = [norm_upper(source[8*i+2*spin+j] for i in range(12) for j in (0, 1))
                       + residuals[spin][0]/h for spin in range(4)]
            sinks = indexed(data, 'bond_sink_upper', 12, 12)
            rows = indexed(data, 'cert_row', 3, 4)
            tube = 4*eta*(576/(h-8*eta) + 1152/(h*(h-8*eta)) + 576/h)
            key = n, int(origin), int(mass > 0)*2-1, hot
            assert key not in fields
            fields[key] = []
            for ch in range(3):
                radius = F(0)
                for spin in range(4):
                    sink = norm_upper(sinks[i][4*ch+spin] for i in range(12))
                    sink += 12*sqrt_integer_upper(n**3)*error
                    radius += sink*sources[spin]
                fields[key].append(expand(rows[ch], tube + 2*radius/(1-2*bound)))
    assert set(fields) == {(n, o, s, h) for n in (36, 39) for o in (0, n//3)
                           for s in (-1, 1) for h in (0, 1)}
    return fields


def sqrt_integer_upper(n):
    scale = 1 << 90
    return F(isqrt(n*scale**2) + 1, scale)


def running_rows(source_dir):
    # N = 2^5 * (N/32). The first omitted atanh-series term bounds
    # the tail after multiplication by the geometric majorant.
    def log_interval(x):
        y = (x-1)/(x+1)
        lower = 2*sum(y**(2*j+1)/(2*j+1) for j in range(32))
        return lower, lower + 2*y**65/(65*(1-y*y))

    left, right = log_interval(F(2))
    endpoints = {}
    for n in (36, 45):
        a, b = log_interval(F(n, 32))
        endpoints[n] = (F(3, 25)/(5*right+b), F(3, 25)/(5*left+a))
    groups = {}
    for name in ('ward_running_pilot.xz', 'ward_running_orbit.xz'):
        pre, *bodies = read(name, source_dir).decode().split('running_field ')
        assert not pre.strip()
        for body in bodies:
            header, *lines = body.splitlines()
            n, seed, hot, sweeps, origin = map(int, header.split()[:5])
            assert n in (36, 45)
            lo, hi, gap = map(dyadic, header.split()[5:])
            sign = 1 if lo > 0 else -1
            a, b = endpoints[n]
            lower, upper = (a, b) if sign > 0 else (-b, -a)
            assert lo <= lower <= upper <= hi and gap > F(1, 20)
            assert gap+lo-8*F(1, 2**70) > F(1, 128)
            assert seed == 30000000+100*n+hot and hot in (0, 1) and sweeps == 48
            key = n, sign, hot, origin
            assert key not in groups
            groups[key] = indexed(tagged(lines), 'cert_row', 3, 4)
    assert set(groups) == {(n, s, h, o) for n in (36, 45) for s in (-1, 1)
                           for h in (0, 1) for o in range(n)}
    return {key: [expand(rows[ch], F(1, 2**43)) for ch in range(3)]
            for key, rows in groups.items()}


def products(x, y):
    terms = [a*b for a in x for b in y]
    return min(terms), max(terms)


def ordered(first, second, channel):
    row, tau = first[channel], second[1]
    x = products(row[:2], tau[2:])
    y = products(row[2:], tau[:2])
    return (x[0]-y[1], x[1]-y[0]) if channel == 0 else (y[0]-x[1], y[1]-x[0])


def symmetric(first, second, channel):
    fwd = ordered(first, second, channel)
    rev = ordered(second, first, channel)
    return tuple((a+b)/2 for a, b in zip(fwd, rev))


def orbit_contraction(running):
    tests = {(36, -1): (206, 1209467), (36, 1): (236, 461353),
             (45, -1): (147, 102337), (45, 1): (129, 33284)}
    # Rounding out to 10^-23 here makes the 80,000 interval products integer operations.
    scale = 10**23
    integer_rows = {key: [(floor(a*scale), ceil(b*scale), floor(c*scale), ceil(d*scale))
                          for a, b, c, d in rows] for key, rows in running.items()}
    for (n, sign), (per_thousand, min_gap) in tests.items():
        worst, least = F(0), None
        for i, j in ((0, 0), (0, 1), (1, 1)):
            for channel in (0, 2):
                lower = upper = positive = negative = 0
                for o in range(n):
                    x = integer_rows[n, sign, i, o]
                    for t in range(n):
                        y = integer_rows[n, sign, j, t]
                        a, b = ordered(x, y, channel)
                        c, d = ordered(y, x, channel)
                        lo, hi = a+c, b+d
                        lower += lo
                        upper += hi
                        positive += max(0, lo)
                        negative += max(0, -hi)
                ratio = F(max(abs(lower), abs(upper)), positive+negative)
                gap = F(min(positive, negative), scale**2*n**2)
                worst = max(worst, ratio)
                least = gap if least is None else min(least, gap)
        assert worst < F(per_thousand, 1000) and least*10**18 > min_gap
        print(n, sign, 'symmetrized P and D on all three orbit pairs:',
              'ratio <', F(per_thousand, 1000), 'decrease >', min_gap, 'x 10^-18')


def check_single_link_price(n):
    volume = n**4
    assert min(F(70360, 10**18), F(15505, 10**18)) > F(1, 2**46)
    assert F(1, 801) > F(1, 1024) and F(1, 128) > F(1, 1024)
    # log base two exponents for the three product caps, then the exceptional hybrids.
    assert 3*(3*75 + 4)*4 == 2748
    assert (2*(4*volume+1)).bit_length() + 2748*volume < (F(67000, 24)-32)*volume
    assert 67000+120+2748 == 69868
    assert (4*volume).bit_length() + 47 < (70000-69868)*volume


def main(source_dir):
    for n in (36, 45):
        check_single_link_price(n)
    fields = bond_rows(source_dir)
    for sign in (-1, 1):
        cold, hot = (fields[36, 0, sign, h] for h in (0, 1))
        assert symmetric(cold, hot, 0)[0] > F(151600, 10**18)
        assert symmetric(hot, hot, 0)[1] < -F(70360, 10**18)
    running = running_rows(source_dir)
    orbit_contraction(running)
    for sign in (-1, 1):
        for hot in (0, 1):
            orbit = [running[45, sign, hot, o] for o in range(45)]
            fields[45, 'full', sign, hot] = [
                tuple(sum(row[ch][j] for row in orbit)/45 for j in range(4)) for ch in range(3)]
        cold, hot = (fields[45, 'full', sign, h] for h in (0, 1))
        assert symmetric(cold, hot, 2)[1] < -F(32690, 10**18)
        assert symmetric(hot, hot, 2)[0] > F(15505, 10**18)
    checks = ((36, 0, 2, F(1, 20)), (39, 13, 0, F(1, 3)), (45, 'full', 0, F(3, 8)))
    for n, origin, channel, price in checks:
        for sign in (-1, 1):
            cold, hot = (fields[n, origin, sign, h] for h in (0, 1))
            forward, reverse = ordered(cold, hot, channel), ordered(hot, cold, channel)
            if forward[1] < 0:
                negative, positive = forward, reverse
            else:
                negative, positive = reverse, forward
            assert negative[1] < 0 < positive[0]
            extremes = [abs(a+b)/(b-a) for a in negative for b in positive]
            assert max(extremes) < price
            gap = min(-negative[1], positive[0])
            margin = floor(gap*10**18)
            scaled = [(floor(x*10**18), ceil(y*10**18)) for x, y in (forward, reverse)]
            print(n, origin, 'P' if channel == 2 else 'D', sign, *scaled,
                  'envelope ratio <', price, 'decrease >', margin, 'x 10^-18')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-dir', type=Path, help='Directory containing the three pinned archives')
    main(parser.parse_args().source_dir)
