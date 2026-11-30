"""Period-45 quadrature errors and paired mass drift at periods 36 and 39."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
import lzma

import numpy as np

from replay_running_rows import log_bounds
from sea_quadrature import read

HERE = Path(__file__).resolve().parent


def legendre_pair(order, z):
    """Legendre denominator and Gaussian Cauchy-transform numerator."""
    p, previous_p = F(1), F(0)
    w, previous_w = F(0), F(0)
    for j in range(order):
        next_p = ((2*j+1)*z*p - j*previous_p)/(j+1)
        next_w = F(1) if j == 0 else ((2*j+1)*z*w - j*previous_w)/(j+1)
        p, previous_p, w, previous_w = next_p, p, next_w, w
    return p, w


def quadrature():
    floors = defaultdict(set)
    with lzma.open(HERE/'ward_running_pilot.xz', 'rt') as stream:
        for line in stream:
            s = line.split()
            if s[:2] == ['running_field', '45']:
                assert s[2] == str(30004500+int(s[3])) and s[4:6] == ['48', '0']
                floors[int(s[3])].add(F(float.fromhex(s[8])))
    assert set(floors) == {0,1} and all(len(v) == 1 for v in floors.values())
    upper_mass = F(3,25)/log_bounds(45)[0]
    # Round up only here; all subsequent error arithmetic is rational.
    upper_mass = F(ceil(upper_mass*2**56), 2**56)
    total, tube = {k:F(0) for k in (12,14,16)}, F(0)
    dimension = 12*45**4
    perturbation = 8*F(1,2**70)
    for values in floors.values():
        g, = values
        x = g/upper_mass
        field_tube = dimension*upper_mass*perturbation/((g-upper_mass)*(g-upper_mass-perturbation))
        assert field_tube < F(18,10**12)
        tube += field_tube
        for k in total:
            p, _ = legendre_pair(k, x)
            total[k] += dimension/((x-1)*(2*k+1)*p*p)
    assert tube < F(31,10**12)
    for k, ceiling in ((12,F(48,10**6)), (14,F(404,10**9)), (16,F(35,10**10))):
        assert total[k]+tube < ceiling
        print('period 45, nodes per field', k, 'tube plus quadrature error <', ceiling)
    # Since log(r) = -2 atanh((1-r)/(1+r)), the first twenty terms
    # and their geometric remainder also enclose the physical odds thresholds.
    for r, cutoff, lower_side in ((F(780723,10**6),F(-24754,10**5),True),
                                  (F(781232,10**6),F(-24688,10**5),False)):
        q = (1-r)/(1+r)
        partial = -2*sum(q**(2*j+1)/(2*j+1) for j in range(20))
        error = 2*q**41/(41*(1-q*q))
        if lower_side:
            assert cutoff+total[14]+tube < partial-error
        else:
            assert cutoff-total[14]-tube > partial
    # Rational diagonal resolvents including multiplicity. Check against an
    # independent atanh series enclosure, even at a pole close to the interval.
    for z in (F(8,5), F(7,3), F(11,2)):
        q = 1/z
        lower = sum(q**(2*j+1)/(2*j+1) for j in range(100))
        upper = lower + q**201/(201*(1-q*q))
        for k in (1, 4, 12, 16):
            p, w = legendre_pair(k, z)
            assert w/p <= lower and upper-w/p <= 1/((z-1)*(2*k+1)*p*p)


def thermal_resolvent_bound(side, shift):
    """Upper scalar normalized heat-trace integral on the periodic 4-torus."""
    scale = 2**16
    one_axis = Counter()
    for k in range(side):
        t = F(min(k, side-k), side)
        # Both inequalities bound 1-cos(2 pi t) from below on [0,1/2].
        y_low, y_high = F(314159,100000)*t, F(314160,100000)*t
        dispersion = max(8*t*t, 2*y_low*y_low*(1-y_high*y_high/6)**2)
        one_axis[floor(scale*dispersion)] += 1
    powers = Counter({0:1})
    for _ in range(4):
        following = Counter()
        for old, number in powers.items():
            for extra, multiplicity in one_axis.items():
                following[old+extra] += number*multiplicity
        powers = following
    assert sum(powers.values()) == side**4
    # Upward rounding per distinct eigenvalue avoids a large common denominator.
    unit = 2**40
    return F(sum(number*ceil(unit/(shift+F(value,scale))**2)
                 for value,number in powers.items()), unit*side**4)


def paired_archive():
    lines = lzma.decompress((HERE/'sea_probes.xz').read_bytes()).decode().splitlines()
    corrections = []
    for line in lines:
        s = line.split()
        if s[0] == 'field':
            n, mass = int(s[1]), float(s[5])
            mu = (4+mass)**2+4
        elif s[0] == 'sea':
            corrections.append(3*n**4*((float(s[4])-mu)/mu))
    groups, gaps = defaultdict(dict), defaultdict(set)
    for row, correction in zip(read(lines), corrections, strict=True):
        n, hot, mass, noise = (row[k] for k in ('n','hot','m','noise'))
        assert row['degree'] == 96 and row['lower'] <= row['upper']
        field = groups[n,hot,mass]
        assert noise not in field
        field[noise] = np.array([row['lower']+correction,row['upper']+correction])
        gaps[n,hot].add(F(row['gap']))
    assert len(groups)==8 and all(len(field)==64 for field in groups.values())
    a, shift = F(1,2592), F(1,1024)
    for n, expected, radius in ((36,(15,19),6),(39,(21,27),7)):
        means, variance = [], F(0)
        heat = thermal_resolvent_bound(n,shift)
        for hot in (0,1):
            negative, positive = (groups[n,hot,float(s*a)] for s in (-1,1))
            assert positive.keys() == negative.keys() and len(gaps[n,hot]) == 1
            order = sorted(positive)
            means.append(np.mean([positive[i]-negative[i][::-1] for i in order],axis=0))
            g, = gaps[n,hot]
            q = a/g
            # atanh(q) <= q + q^3/[3(1-q^2)].
            integral = (g+shift)*(q+q**3/(3*(1-q*q)))
            variance += 12*n**4*heat*integral**2/64
        assert groups[n,0,float(a)].keys().isdisjoint(groups[n,1,float(a)])
        drift = means[1]-means[0][::-1]
        assert (floor(drift[0]),ceil(drift[1])) == expected
        assert 200*variance < radius**2
        print('period', n, 'numerical paired log odds in', expected,
              'ideal 99% simultaneous radii <=', radius, 'variance <', F(ceil(1000*variance),1000))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    quadrature()
    paired_archive()
