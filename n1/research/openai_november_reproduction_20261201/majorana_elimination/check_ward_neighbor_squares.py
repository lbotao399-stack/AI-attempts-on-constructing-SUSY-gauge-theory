"""Replay positive two-clock source tests against the two thermal-origin archives."""
from fractions import Fraction
from itertools import product
from math import ceil

from check_matched_seams import read
from check_winding import load_archive


def square_coefficients(spin, directions):
    """Expand the real two-clock form in the raw ordered matrix entries."""
    coefficients = {}
    for left, right in product(range(4), repeat=2):
        shift = spin * (left//2 + right//2 - 1)
        key = shift, spin, 'EB'[left%2], 'EB'[right%2]
        coefficients[key] = coefficients.get(key, 0) + directions[left]*directions[right]
    return {key: value for key, value in coefficients.items() if value}


def upper_endpoint(coefficients, field):
    total = sum(c * field[key][int(c > 0)] for key,c in coefficients.items())
    return Fraction(total, sum(abs(c) for c in coefficients.values()))


def check_stored_planes():
    archive0 = load_archive("matched_seams.json.xz",
        "6ee9fb84c389621bf20fb3102030c4c77d5c0b7adcd5c3080fbc86d42604ffe4")
    archive1 = load_archive("winding_origin1.json.xz",
        "b9b3ee16eacd85f7d6e7be16e70f6c2f451a5dfc3b807fe13d898aef0cdf59bc")
    samples = {}
    gaps = []
    for start, other in zip(archive0, archive1, strict=True):
        period, hot = start['N'], start['hot']
        assert (period, hot, 1) == (other['N'], other['hot'], other['origin'])
        second = other['profile']['1']
        assert start['thermal']['raw_sha256'] == second['origin0_raw_sha256']
        for origin, record in enumerate((start['thermal'], second)):
            headers, planes = read(record, period, hot, origin)
            for header in headers:
                low, high, floor = (Fraction(float.fromhex(x)) for x in header[5:])
                gaps.append(floor-max(abs(low),abs(high)))
            for mass in (-1,1):
                samples[period,mass,origin,hot] = {
                    key[1:]: value for key,value in planes.items() if key[0]==mass}
    assert min(gaps) == Fraction(4943088917179405, 288230376151711744) > Fraction(1,64)
    radius = Fraction(1,2**60)
    assert min(gaps)-16*radius > Fraction(1,128)
    assert 2*(2*24*6*128 + 36*128**2*16) == 18948096 < 2**27
    assert 2**27*radius == Fraction(1,2**33) < Fraction(1647,10**12)
    tests = [(36,(1,0,-1,3),25,-36087), (45,(2,-4,1,-4),121,-9423),
             (48,(2,1,-1,-1),25,-1647)]
    for period, directions, price, limit in tests:
        coeff = square_coefficients(-1, directions)
        assert sum(map(abs,coeff.values())) == price
        values = [upper_endpoint(coeff,samples[period,mass,origin,hot])
                  for mass,origin,hot in product((-1,1),(0,1),(0,1))]
        assert ceil(max(values)*10**12) == limit
        print(period, directions, [ceil(value*10**12) for value in values])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    check_stored_planes()
