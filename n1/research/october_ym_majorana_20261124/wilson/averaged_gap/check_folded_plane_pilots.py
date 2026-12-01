"""Replay both Ward mass endpoints, including forward and backward thermal cuts."""
from fractions import Fraction
import hashlib
from itertools import product
import lzma
from pathlib import Path


def number(word):
    return Fraction(float.fromhex(word))


def add(*boxes):
    return tuple(sum(column) for column in zip(*boxes))


def scale(box, weight):
    lo, hi = box
    return (weight * lo, weight * hi) if weight >= 0 else (weight * hi, weight * lo)


def subtract(left, right):
    return add(left, scale(right, -1))


def check_rows(planes, rows):
    spin_rows = {}
    for spin in (-1, 1):
        def sink(shift, left):
            return add(planes[shift, spin, left, 'E'], planes[shift, spin, left, 'B'])

        electric = subtract(sink(1, 'E'), sink(-1, 'E'))
        magnetic = subtract(sink(1, 'B'), sink(-1, 'B'))
        spin_rows[spin] = (add(sink(0, 'E'), sink(0, 'B')), electric, subtract(magnetic, electric))
    assert set(rows) == {0, 1, 2}
    for channel, values in rows.items():
        plus, minus = spin_rows[1][channel], spin_rows[-1][channel]
        paired = ((subtract(plus, minus), add(plus, minus)) if channel == 0 else
                  (scale(add(plus, minus), Fraction(1, 2)), scale(subtract(plus, minus), Fraction(1, 2))))
        for i, (lo, hi) in enumerate(paired):
            left, right = values[2*i:2*i+2]
            assert left <= right and max(lo, left) <= min(hi, right)


def read():
    packed = Path(__file__).with_name('ward_cap_spin_pilots.xz').read_bytes()
    assert hashlib.sha256(packed).hexdigest() == '266f07a6aad7bbfaf98ff53925d6bf41daa9556478548cc5bab9f0e26a679642'
    prefix, *records = lzma.decompress(packed).decode('ascii').split('running_field ')
    assert not prefix
    all_planes = {}
    for record in records:
        header, *lines = record.splitlines()
        n, seed, hot, sweeps, origin, lo, hi, gap = header.split()
        n, seed, hot, sweeps, origin = map(int, (n, seed, hot, sweeps, origin))
        assert seed == 30000000 + n * 100 + hot and sweeps == 48 and origin == 0
        lo, hi = number(lo), number(hi)
        sign = 1 if lo > 0 else -1
        assert lo <= Fraction(sign, 2592) <= hi and number(gap) > max(abs(lo), abs(hi))
        planes, rows = {}, {}
        for line in lines:
            fields = line.split()
            if fields[0] == 'cert_plane_gram':
                _, _, shift, spin, left, right, *limits = fields
                key = int(shift), int(spin), left, right
                a, b, c, d = map(number, limits)
                assert a <= b and c <= 0 <= d and key not in planes
                planes[key] = a, b
            elif fields[0] == 'cert_row':
                channel = int(fields[1])
                assert len(fields) == 6 and channel not in rows
                rows[channel] = tuple(map(number, fields[2:]))
        assert set(planes) == set(product(range(-(n//3), n-n//3), (-1, 1), 'EB', 'EB'))
        check_rows(planes, rows)
        assert (n, hot, sign) not in all_planes
        all_planes[n, hot, sign] = planes
    assert set(all_planes) == set(product((36, 45, 48), (0, 1), (-1, 1)))
    return all_planes


def upper_bound(planes, shift, spin, electric, magnetic):
    direction = {'E': electric, 'B': magnetic}
    return sum(scale(planes[shift, spin, x, y], direction[x]*direction[y])[1]
               for x, y in product('EB', repeat=2)) / (electric**2 + magnetic**2)


def check_short_lags(planes):
    """Bound affine functions at the endpoints of each hot-weight interval."""
    def reading(n, sign, weight, shift, spin, probe):
        pairs = product('EB', repeat=2) if probe == 'full' else [(probe, probe)]
        return add(*(add(scale(planes[n, 0, sign][shift, spin, x, y], 1-weight),
                         scale(planes[n, 1, sign][shift, spin, x, y], weight)) for x, y in pairs))

    def excess(n, sign, weight, probe):
        return subtract(scale(reading(n, sign, weight, -1, 1, probe), 16),
                        reading(n, sign, weight, -1, 1, 'full'))

    for w in (0, 1):
        assert excess(36, -1, w, 'B')[0] > Fraction(1, 10**6)
    for w in (0, Fraction(1, 5)):
        assert reading(36, 1, w, 0, -1, 'full')[1] < -Fraction(5, 10**7)
    for w in (Fraction(1, 5), 1):
        assert excess(36, 1, w, 'E')[0] > Fraction(3, 10**6)
    for sign in (-1, 1):
        for w in (0, Fraction(1, 100)):
            assert reading(45, sign, w, 0, 1, 'full')[1] < -Fraction(1, 10**8)
        for w in (Fraction(1, 100), 1):
            assert reading(45, sign, w, 0, -1, 'full')[1] < -Fraction(1, 10**8)
        for w in (0, 1):
            left, center, right = [reading(48, sign, w, shift, -1, 'full') for shift in (-1, 0, 1)]
            assert subtract(add(left, right), scale(center, 2))[1] < -Fraction(8, 10**7)
    for w in (0, 1):
        assert reading(48, -1, w, -1, 1, 'B')[1] < -Fraction(4, 10**8)
        assert excess(48, 1, w, 'E')[0] > Fraction(1, 10**6)


def main():
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    planes = read()
    check_short_lags(planes)
    tests = {36: (0, -1, 1, 0, 2449196), 45: (0, -1, 1, -5, 4178),
             48: (-1, -1, 5, -1, 148062)}
    for n, (shift, spin, e, b, margin) in tests.items():
        for hot, sign in product((0, 1), (-1, 1)):
            sample = planes[n, hot, sign]
            upper = (upper_bound(sample, shift, spin, e, b)
                     + upper_bound(sample, n//3-shift, -spin, e, b)) / 2
            assert 10**12 * upper < -margin
        print(n, 'folded quadratic form below', -margin, '/ 10^12')
    count = sum(map(len, planes.values()))
    assert count == 4128
    print(count, 'plane intervals;', 6*len(planes), 'complete-current spin readouts cross-checked')


if __name__ == '__main__':
    main()
