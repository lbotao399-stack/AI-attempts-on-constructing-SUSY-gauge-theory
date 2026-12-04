"""Replay the period-36 separated clocks using the previously fixed calibration weights."""
from fractions import Fraction
from itertools import product
from math import ceil, floor, isqrt

from check_heavy_ward_reflection import intersects, readings
from check_rhmc_ward_continued_fields import certified, read_receipt
from check_rhmc_ward_first_batches import mean
from check_ward_thermal_planes import certified_planes, load
from check_winding_origins import add, determinant, difference, times


def validated_origin(origin, raw, earlier, central):
    mass = Fraction(-1, 2592)
    direct = certified(raw, origin, 36, -1)
    previous = certified(earlier, origin, 36, -1)
    assert all(intersects(x, y) for a, b in zip(direct, previous, strict=True)
               for x, y in zip(a, b, strict=True))
    current = certified_planes(raw, mass, range(-12, 24))
    pilot = certified_planes(central, mass, (-1, 0, 1))
    for key, value in pilot.items():
        assert all(intersects(x, y) for x, y in zip(current[key], value, strict=True))
    readings(current, direct)
    return {key: value[0] for key, value in current.items()}


def clock_samples():
    selected = load('ward_earlier_planes36.json.xz')
    starts = load('rhmc_ward_continued_fields.json.xz')['starts']
    central = load('ward_thermal_planes36.json.xz')
    jobs, fields = set(), {}
    for chain in range(8):
        header, *reference = read_receipt(starts[f'b08-abs02-36-{chain}'])
        fixed = read_receipt(central[f'b08-diagonal03-36-{chain}-0'])
        rec = selected[f'b08-earlier03-36-{chain}-0']
        assert rec['exit'] == '0' and rec['account'].startswith('COMPLETED|16|')
        assert rec['job'] not in jobs
        jobs.add(rec['job'])
        by_time = {}
        for origin, row, old, new in zip((0, 9, 18, 27), reference, fixed, read_receipt(rec), strict=True):
            assert row['origin'] == old['origin'] == new['origin'] == origin
            assert row['sha256'] == old['field_sha256'] == new['field_sha256'] == header['sha256']
            by_time[origin] = validated_origin(origin, new['ward'], row['ward'], old['ward'])
        fields[chain] = header['sha256'], by_time
    assert len(jobs) == len(selected) == 8
    return fields


def clock_fields():
    return {chain: {key: mean([row[key] for row in by_time.values()]) for key in by_time[0]}
            for chain, (_, by_time) in clock_samples().items()}


def fixed_readings(fields):
    weights = ((1, 8), (4, 11), (6, 5))
    q = Fraction(1, 30000)
    tail = 6 * 36**4 * q**6 / (80 * (1-q))
    lift = 2 * 2 * 36 * 105 * max(Fraction(103, 10**27), Fraction(41, 10**26), tail/(1-tail))
    plane = {}
    for key in fields[1]:
        lo, hi = (sum(weight * fields[i][key][side] for i, weight in weights)/24 for side in (0, 1))
        plane[key] = (lo-lift, hi+lift)
    _, _, _, direct = readings({key: (value, (0, 0)) for key, value in plane.items()})
    return plane, direct


def diagonal(plane, shift, spin):
    pairs = [plane[shift, spin, i, j] for i, j in product('EB', repeat=2)]
    return pairs[0], tuple(map(sum, zip(*pairs, strict=True)))


def outward(x, scale):
    return floor(scale*x[0]), ceil(scale*x[1])


def verify():
    plane, direct = fixed_readings(clock_fields())
    tau, tau2 = direct[1]
    def electric_slope(spin):
        return difference(add(plane[1, spin, 'E', 'E'], plane[1, spin, 'E', 'B']),
                          add(plane[-1, spin, 'E', 'E'], plane[-1, spin, 'E', 'B']))
    a = electric_slope(-1)
    slope = electric_slope(1)
    b = -slope[1], -slope[0]
    assert a[0] > 0 and b[0] > 0 and tau[1] < 0
    norms = [diagonal(plane, 1-2*k, 1) for k in range(1, 6)]
    assert all(low > 0 for pair in norms for low, _ in pair)
    for k in range(1, 6):
        he, hw = [tuple(max(x[i], y[i]) for i in (0, 1))
                  for x, y in zip(norms[0], norms[k-1], strict=True)]
        assert 4*tau[1]**2*he[0]*hw[0] > k**2*b[1]**4
    reverse = diagonal(plane, -1, -1)
    assert all(v[1] < 0 for v in reverse)
    # Direct sign and failure of forward log-convexity on the third earlier clock.
    numerator = determinant(direct[1], direct[2])
    assert norms[1][1][0]**2 > norms[0][1][1]*norms[2][1][1]
    assert outward(numerator, 10**18) == (-715337, -714451)
    print('direct P/Z^2 and delta/Z^2 x 10^18',
          outward(numerator, 10**18), outward(determinant(direct[0], direct[1]), 10**18))
    print('reverse E and ww at t-1 x 10^12', [outward(v, 10**12) for v in reverse])
    for width in (Fraction(0), Fraction(1, 2*10**9), Fraction(1, 10**8)):
        # Each mixing coordinate and each of the four norms moves independently.
        bmin = b[0] - 2*width
        sum_e, sum_w = [sum(1/(v[1]+width) for v in series)
                        for series in zip(*norms[:2], strict=True)]
        ratio2 = 4*(abs(tau[0])+width)**2/(bmin**4*sum_e*sum_w)
        eta = Fraction(isqrt(ceil(ratio2*10**10)-1)+1, 10**5)
        assert ratio2 <= eta**2 < 1
        upper = -(1-eta)*bmin**3*sum_e/2
        assert upper < numerator[0]
        if width == Fraction(1, 10**8):
            assert eta <= Fraction(879,1000) and upper <= Fraction(-1356000,10**18)
        print('width, eta upper, 10^18 P/Z^2 upper', width, eta, ceil(upper*10**18))
    # Supply a common finite-energy model for every point in the widest box.
    # At t-1 the two large nodes each have the same prescribed diagonal mass.
    width = Fraction(1, 10**8)
    tail = Fraction(1, 10**7)
    for early, earlier in zip(*norms[:2], strict=True):
        m0 = (early[0]-width-2*tail, early[1]+width-2*tail)
        m1 = (earlier[0]-width-tail*Fraction(5,256), earlier[1]+width-tail*Fraction(5,256))
        assert m0[1] < m1[0] and m1[1] < 9*m0[0]
    # Only tails carry mixed weights. Invert the two moment equations.
    bmax, amax = b[1]+2*width, a[1]+2*width
    for node, other in ((8,16), (16,8)):
        cross_bound = (other**12*bmax+amax)/(abs(other**12-node**12)*(node**2-1))
        assert cross_bound < tail
    print('four positive matrix atoms realize every reduced six-coordinate choice')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    verify()
