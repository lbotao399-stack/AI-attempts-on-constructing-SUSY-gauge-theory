"""Rational deterministic Frullani remainders per site for the physical Wilson Pfaffian."""
import argparse
import base64
import json
import lzma
import re
import zlib

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial
from pathlib import Path

DELTA = F(1, 2592)
ORDER = 192


@lru_cache(None)
def return_moments(side):
    # Average of cos(p)^j over the one-dimensional periodic momenta.
    return [
        F(sum(comb(j, u) for u in range(j+1) if (2*u-j) % side == 0), 2**j)
        for j in range(ORDER+1)
    ]


@lru_cache(None)
def heat_series(side, t):
    # Return a lower bound on exp(t) and an upper bound on mean exp(t cos(p)).
    term = F(1)
    exponential = term
    torus = term
    for j, moment in enumerate(return_moments(side)[1:], 1):
        term *= t/j
        exponential += term
        torus += term*moment
    remainder = term*t/(ORDER+1)/(1-t/(ORDER+2))
    return exponential, torus + remainder


def free_heat(side, t):
    exponential, torus = heat_series(side, t)
    return (torus/exponential)**4


def spin_caps():
    # List both half-walks separately. Clifford words use ordered products
    # of increasing gamma labels. Only equal masks give a scalar on joining.
    paths = {((0, 0, 0, 0), (1,) + (0,)*15): 1}
    caps = {}
    for half in range(1, 5):
        following = defaultdict(int)
        for (pos, co), count in paths.items():
            for dim in range(4):
                mask = 1 << dim
                for direction in [-1, 1]:
                    new_pos = list(pos)
                    new_pos[dim] += direction
                    new_co = list(co)
                    for key, val in enumerate(co):
                        sign = (-1)**((key >> (dim+1)).bit_count())
                        new_co[key ^ mask] += direction*sign*val
                    if any(new_co):
                        following[tuple(new_pos), tuple(new_co)] += count
        paths = following
        if half == 1:
            continue
        buckets = defaultdict(list)
        for (pos, co), count in paths.items():
            buckets[pos].append((co, count))
        signs = [(-1)**(s.bit_count()*(s.bit_count()-1)//2) for s in range(16)]
        total = 0
        for pos, bucket in buckets.items():
            opposite = tuple(-p for p in pos)
            for co, count in bucket:
                for other, multiplicity in buckets[opposite]:
                    scalar = sum(a*b*c for a, b, c in zip(co, other, signs))
                    total += count*multiplicity*abs(scalar)
        degree = 2*half
        caps[degree] = F(total, 8**degree)
    assert caps == {4: F(3,128), 6: F(33,2048), 8: F(1743,131072)}
    return caps


def short_tail(side, T, degree, caps):
    # For t <= T replace exp(-m t) by 1/(1-delta*T).
    cutoff = 32
    y = 4*T
    terms = [F(1)]
    for j in range(1, 65):
        terms.append(terms[-1]*y/j)
    exp_upper = sum(terms) + terms[-1]*y/65/(1-y/66)
    total = F(0)
    for k in range(max(4,degree+1), cutoff+1):
        if k % 2 and k < side:
            continue
        _, torus = heat_series(side, F(k,4))
        cap = min(F(1), F(factorial(k), k**k)*torus**4, caps.get(k,F(1)))
        tail_probability = 1-sum(terms[:k])/exp_upper
        total += cap*tail_probability/k
    k = cutoff+1
    total += y**k/(factorial(k)*k)/(1-y/(k+1))
    return 6*total/(1-DELTA*T)


def long_tail(side, T):
    # exp(-lambda*t)/t is convex for every real lambda. The trapezoid
    # majorizes its integral, including the negative free shifted eigenvalue.
    breaks = [T] + [F(b) for b in (2,4,8,16,32,64) if b>T]
    total = F(0)
    def integrand_bound(t):
        return free_heat(side,t)/(t*(1-DELTA*t))
    for left, right in zip(breaks, breaks[1:]):
        step = (right-left)/16
        last = integrand_bound(left)
        for j in range(1,17):
            current = integrand_bound(left+j*step)
            total += step*(last+current)/2
            last = current
    # With h>=1/4096, split the final integral at t=4096.
    # int_64^4096 1/t + int_4096^inf exp(-(t-64)/4096)/4096 < 6.
    total += 6*free_heat(side,F(64))/(1-64*DELTA)
    return 6*total


def upper_thousandth(bound):
    return (1000*bound.numerator + bound.denominator-1)//bound.denominator


def log_lower(u):
    q = (u-1)/(u+1)
    return 2*sum(q**(2*j+1)/(2*j+1) for j in range(18))


def authenticated_gaps(path):
    result = {}
    with lzma.open(path, 'rb') as source:
        for record in source:
            encoded, checksum = record.split()
            raw = zlib.decompress(base64.b64decode(encoded, validate=True))
            assert zlib.crc32(raw) == int(checksum)
            identity, header = raw.decode().splitlines()[:2]
            name, digest = identity.split()
            assert name == 'untranslated_sha256' and re.fullmatch(r'[a-f0-9]{64}',digest)
            name, side, seed, hot, sweeps, massless_gap = header.split()
            assert name == 'moments'
            label = f'c{side}{hot}s{sweeps}'
            assert label not in result
            gap = F(float.fromhex(massless_gap))-DELTA
            result[label] = (seed,digest,gap)
    return result


def physical_receipts(energy_path, price_path, remainders, gaps=None):
    energy = json.loads(energy_path.read_text())
    prices = json.loads(price_path.read_text())
    margins = {
        (36,8): F(123,100), (39,8): F(111,100),
        (36,16): F(1,4), (39,16): F(1,4),
        (36,48): F(14,1000), (39,48): F(1,100),
        (42,16): F(27,100), (48,16): F(3,10),
    }
    for (side, sweeps), margin in sorted(margins.items()):
        keys = [f'c{side}{hot}s{sweeps}' for hot in (0,1)]
        bounds = []
        for hot, key in enumerate(keys):
            records = [energy[key],prices[key]]
            digests = [re.findall(r'untranslated_sha256 ([a-f0-9]{64})', raw) for raw in records]
            assert len(digests[0]) == 1 and digests[0] == digests[1]
            heads = [raw.splitlines()[0].split()[:5] for raw in records]
            assert heads[0] == heads[1] and heads[0][0] == 'center'
            assert tuple(map(int, (heads[0][1],heads[0][3],heads[0][4]))) == (side,hot,sweeps)
            if gaps is not None:
                seed, digest, gap = gaps[key]
                assert seed == heads[0][2] and digest == digests[0][0] and gap > F(1,1024)
            words = energy[key].split('plaquette_energy ')[1].split()[:2]
            lo, hi = [F(float.fromhex(v)) for v in words]
            assert 0 < lo <= hi
            bounds.append((lo,hi))
        c = F(float.fromhex(prices[keys[1]].split('surface_price 32 ')[1].split()[0]))
        log_side = 5*log_lower(F(2)) + log_lower(F(side,32))
        t = 8*c*log_side
        center = 6/sum(t**j/factorial(j) for j in range(80))
        energy_margin = 4*log_side*(bounds[1][0]-bounds[0][1])/side**4
        assert energy_margin > 0 and c > 0
        degree = 4 if sweeps == 48 else 2
        sea = 2*remainders[side,degree]
        if degree == 4:
            sea += 4*bounds[0][1]/(side**4*(4-DELTA)**4)
        assert energy_margin-sea-center > margin
        print(side,sweeps,'log cold/hot odds per site >',margin)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--receipts', type=Path, nargs=2, metavar=('ENERGY_JSON','PRICE_JSON'))
    parser.add_argument('--gap-archive',type=Path,help='authenticate the spatial floor from native moment records')
    args = parser.parse_args()
    if args.gap_archive and not args.receipts:
        parser.error('--gap-archive requires --receipts')
    remainders = {}
    caps = spin_caps()
    for side in (36,39,42,48):
        for degree, T, limit in [(2,F(1),180), (4,F(31,16),53), (6,F(33,16),40)]:
            short = short_tail(side,T,degree,caps)
            long = long_tail(side,T)
            # Round the two exact bounds individually before adding to avoid
            # constructing a single fraction with a large common denominator.
            upper = upper_thousandth(short) + upper_thousandth(long)
            print(side, degree, T, upper, '/ 1000 per lattice site')
            assert upper <= limit
            remainders[side,degree] = F(upper,1000)
    if args.receipts:
        gaps = authenticated_gaps(args.gap_archive) if args.gap_archive else None
        physical_receipts(*args.receipts, remainders, gaps)
        if gaps is None:
            print('Odds comparisons conditional on the stated spatial gaps.')
