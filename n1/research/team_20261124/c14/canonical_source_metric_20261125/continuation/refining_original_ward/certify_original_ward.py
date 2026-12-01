#!/usr/bin/env python3
"""Integer interval certificate for the original PR75 six-channel Ward fit.

All spatial momentum modes, the complete electric+magnetic spectator, and
the nonconstant electric contribution at zero spatial momentum are kept.
The displayed entries are the g -> 0 limits of the PR75 amplitudes/(12*g^2).
Only exact integer/Fraction operations enter a successful certificate.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import factorial, isqrt
from pathlib import Path
import hashlib
import json


BITS = 192
UNIT = 1 << BITS


def ceildiv(a, b):
    return -((-a) // b)


class Interval:
    __slots__ = ('lo', 'hi')

    def __init__(self, value=0, upper=None, *, raw=False):
        if raw:
            self.lo, self.hi = int(value), int(upper)
        else:
            value = Fraction(value)
            upper = value if upper is None else Fraction(upper)
            self.lo = value.numerator * UNIT // value.denominator
            self.hi = ceildiv(upper.numerator * UNIT, upper.denominator)
        assert self.lo <= self.hi

    def __add__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi, raw=True)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo, raw=True)

    def __sub__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        return self + -interval(other)

    def __rsub__(self, other):
        return interval(other) + -self

    def __mul__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = interval(other)
        pp = (self.lo*other.lo, self.lo*other.hi,
              self.hi*other.lo, self.hi*other.hi)
        return Interval(min(pp)//UNIT, ceildiv(max(pp), UNIT), raw=True)

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo > 0 or self.hi < 0, (self.lo, self.hi)
        return Interval(UNIT*UNIT//self.hi,
                        ceildiv(UNIT*UNIT, self.lo), raw=True)

    def __truediv__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        return self * interval(other).reciprocal()

    def __rtruediv__(self, other):
        return interval(other) * self.reciprocal()

    def square(self):
        if self.lo <= 0 <= self.hi:
            a, b = 0, max(self.lo*self.lo, self.hi*self.hi)
        else:
            a, b = sorted((self.lo*self.lo, self.hi*self.hi))
        return Interval(a//UNIT, ceildiv(b, UNIT), raw=True)

    def sqrt(self):
        assert self.lo >= 0
        a, b = isqrt(self.lo*UNIT), isqrt(self.hi*UNIT)
        if b*b < self.hi*UNIT:
            b += 1
        return Interval(a, b, raw=True)

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        out, base = Interval(1), self
        while n:
            if n & 1:
                out = out*base
            n >>= 1
            if n:
                base = base.square()
        return out

    def widen(self, radius):
        return self + Interval(-Fraction(radius), Fraction(radius))

    def decimal_bounds(self, places=12):
        scale = 10**places
        a, b = self.lo*scale//UNIT, ceildiv(self.hi*scale, UNIT)
        def show(z):
            sign = '-' if z < 0 else ''
            z = abs(z)
            return f'{sign}{z//scale}.{z%scale:0{places}d}'
        return [show(a), show(b)]

    def record(self):
        return {'lower_numerator': str(self.lo),
                'upper_numerator': str(self.hi),
                'denominator_power_of_two': BITS,
                'outward_decimal_bounds': self.decimal_bounds()}


def interval(x):
    return x if isinstance(x, Interval) else Interval(x)


class Jet:
    """Value and first derivative with respect to the original bare mass."""
    __slots__ = ('v', 'd')

    def __init__(self, value=0, derivative=0):
        self.v, self.d = interval(value), interval(derivative)

    def __add__(self, other):
        other = jet(other)
        return Jet(self.v+other.v, self.d+other.d)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, -self.d)

    def __sub__(self, other):
        return self + -jet(other)

    def __rsub__(self, other):
        return jet(other) + -self

    def __mul__(self, other):
        other = jet(other)
        return Jet(self.v*other.v, self.d*other.v+self.v*other.d)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = jet(other)
        r = other.v.reciprocal()
        return Jet(self.v*r, (self.d-self.v*r*other.d)*r)

    def __rtruediv__(self, other):
        return jet(other)/self

    def square(self):
        return Jet(self.v.square(), 2*self.v*self.d)

    def sqrt(self):
        r = self.v.sqrt()
        assert r.lo > 0
        return Jet(r, self.d/(2*r))

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        out, base = Jet(1), self
        while n:
            if n & 1:
                out = out*base
            n >>= 1
            if n:
                base = base.square()
        return out

    def widen(self, radius):
        return Jet(self.v.widen(radius), self.d.widen(radius))


def jet(x):
    return x if isinstance(x, Jet) else Jet(x)


def atan_reciprocal(q, count):
    value = sum((Fraction((-1)**k, (2*k+1)*q**(2*k+1))
                 for k in range(count)), Fraction())
    nxt = Fraction((-1)**count, (2*count+1)*q**(2*count+1))
    return Interval(min(value, value+nxt), max(value, value+nxt))


@lru_cache(maxsize=None)
def cosine_table(n):
    assert n % 4 == 0
    pi = 16*atan_reciprocal(5, 100)-4*atan_reciprocal(239, 32)
    assert 3*UNIT < pi.lo < pi.hi < 4*UNIT
    count = 64
    # Taylor remainder: |x|<=2. This is an exact integer comparison.
    assert 2**(2*count+2)*UNIT < factorial(2*count+2)
    vals = [Interval(1)]
    for j in range(1, n//4):
        xx = (2*j*pi/n).square()
        term, total = Interval(1), Interval(1)
        for k in range(1, count+1):
            term = -term*xx/((2*k-1)*(2*k))
            total = total+term
        vals.append(total+Interval(-1, 1, raw=True))
    vals.append(Interval(0))
    return vals+[-vals[n//2-j] for j in range(n//4+1, n//2+1)]


def multiplicity(coords, n):
    out = 6
    for v in Counter(coords).values():
        out //= factorial(v)
    for v in coords:
        out *= 1 if v in (0, n//2) else 2
    return out


@lru_cache(maxsize=None)
def geometry(n):
    assert n % 12 == 0 and n >= 12
    t = n//3
    cosines = cosine_table(n)
    out = []
    for coords in combinations_with_replacement(range(n//2+1), 3):
        mult = multiplicity(coords, n)
        if coords == (0, 0, 0):
            out.append((coords, mult, None))
            continue
        aa = [1-cosines[j] for j in coords]
        w = sum(aa, Interval())
        ss = sum((a*(2-a) for a in aa), Interval())
        magnetic = sum((2*(aa[i]+aa[j])*(1-aa[i]/2)*(1-aa[j]/2)
                        for i,j in combinations(range(3), 2)), Interval())
        cosh_g = 1+w
        sinh_g_sq = w*(2+w)
        sinh_g = sinh_g_sq.sqrt()
        rho_g = 1/(cosh_g+sinh_g)
        r = rho_g**t
        r2, r3 = r.square(), r**3
        periodic = (r+r2)/(2*sinh_g*(1-r3))
        periodic_difference = -(r-r2)/(2*(1-r3))
        electric = -(3-w/2)*sinh_g_sq+ss*(1+cosh_g)/2
        out.append((coords, mult, (w, ss, magnetic, electric, cosh_g,
                                  sinh_g_sq, periodic, periodic_difference)))
    assert sum(x[1] for x in out) == n**3
    return tuple(out)


def power_sum(x, count):
    """Return x**count and sum(x**j, 0<=j<count), by finite recursion."""
    if count == 0:
        return Jet(1), Jet(0)
    p, s = power_sum(x, count//2)
    pp, ss = p.square(), s*(1+p)
    return (pp*x, ss+pp) if count & 1 else (pp, ss)


def matrix(n, lower_scaled_mass, upper_scaled_mass=None):
    t = n//3
    upper_scaled_mass = (lower_scaled_mass if upper_scaled_mass is None
                         else upper_scaled_mass)
    m = Jet(Interval(Fraction(lower_scaled_mass, n**4),
                     Fraction(upper_scaled_mass, n**4)), 1)
    ans = [[Jet(), Jet(), Jet()], [Jet(), Jet(), Jet()]]
    for coords, mult, data in geometry(n):
        if data is None:
            u = 1+m
            d = (u-1/u)/2
            sf2 = d.square()
            ut = u**t
            un = ut**3
            _, gs = power_sum(u.square(), t//2)
            f = ut*gs/(1+un)
            df = -(ut+ut.square())/(2*u*(1+un))
            # All six harmonic entries AND all nonconstant temporal electric
            # modes: sum magnetic=1/N, sum electric=-2/N at separated times.
            row = [[sf2*f/n, -2*sf2*f/n, -d*f/n],
                   [3*d*df/n, -2*d*df/n, -3*df/n]]
        else:
            w, ss, mag, ele, cg, sg2, gg, dg = data
            u = 1+m+w
            cf = (u.square()+1+ss)/(2*u)
            sf2 = cf.square()-1
            sf = sf2.sqrt()
            rf = 1/(cf+sf)
            r = rf**t
            rr, rrr = r.square(), r**3
            f = (r-rr)/(2*u*sf*(1+rrr))
            df = -(r+rr)/(2*u*(1+rrr))
            d = u-cf
            d_gdf = cg*gg*sf2*f+cf*dg*df
            d_dgf = cg*dg*df+cf*sg2*gg*f
            d_gf = cg*gg*df+cf*dg*f
            row = [[-(mag+ele)*d_gdf,
                    ele*d_gdf-mag*d_dgf,
                    (mag+ele)*gg*d*f],
                   [(mag-ele)*d*d_gf,
                    ele*d*d_gf,
                    -(mag-ele)*gg*df-2*mag*dg*f]]
        for i in range(2):
            for j in range(3):
                ans[i][j] = ans[i][j]+row[i][j]*mult
    return [[v/n**3 for v in row] for row in ans]


def ward_fit(rows):
    s1, t1, c1 = rows[0]
    s2, t2, c2 = rows[1]
    determinant = c1*t2-c2*t1
    mass = (s2*t1-s1*t2)/determinant
    return mass, determinant


def certify(n, lower, upper):
    assert lower < upper <= 0
    left, right = matrix(n, lower), matrix(n, upper)
    whole = matrix(n, lower, upper)
    left_fit, _ = ward_fit(left)
    right_fit, _ = ward_fit(right)
    fit, det = ward_fit(whole)
    assert left_fit.v.hi < 0 < right_fit.v.lo
    assert det.v.lo > 0 and fit.d.lo > UNIT//2
    radius = Fraction(1, 100*n**8)
    perturbed = [[v.widen(radius) for v in row] for row in whole]
    left_perturbed = [[v.widen(radius) for v in row] for row in left]
    right_perturbed = [[v.widen(radius) for v in row] for row in right]
    pfit, pdet = ward_fit(perturbed)
    lpfit, _ = ward_fit(left_perturbed)
    rpfit, _ = ward_fit(right_perturbed)
    assert lpfit.v.hi < 0 < rpfit.v.lo
    assert pdet.v.lo > 0 and pfit.d.lo > UNIT//2
    names = [['s1','tau1','c1'],['s2','tau2','c2']]
    powers = [[7,5,7],[8,8,4]]
    entries = {}
    for i in range(2):
        for j in range(3):
            v=whole[i][j]
            entries[names[i][j]] = {
                'value': v.v.record(), 'mass_derivative': v.d.record(),
                'display_scaling_power': powers[i][j],
                'scaled_value': (v.v*n**powers[i][j]).record()}
    return {
        'period': n, 'separation': n//3, 'original_sites': n**4,
        'original_links': 4*n**4, 'original_majorana_generators': 12*n**4,
        'spatial_modes_with_multiplicity': n**3,
        'signed_permutation_orbits': len(geometry(n)),
        'root_scaled_mass_bracket': [str(lower),str(upper)],
        'root_mass_bracket': [str(Fraction(lower,n**4)),str(Fraction(upper,n**4))],
        'entire_bracket_within_fixed_transfer_window':
            Fraction(lower,n**4)>=-Fraction(1,2592),
        'entire_bracket_within_old_signed_flat_window':
            Fraction(lower,n**4)>=-Fraction(1,54*n**2),
        'entire_bracket_within_all_compact_first_block_gap_window':
            Fraction(lower,n**4)>=-Fraction(1,216),
        'normalized_six_entries': entries,
        'scaled_ward_mass_left': (left_fit.v*n**4).record(),
        'scaled_ward_mass_right': (right_fit.v*n**4).record(),
        'mass_response_on_whole_bracket': fit.d.record(),
        'scaled_determinant_N9': (det.v*n**9).record(),
        'coefficientwise_C1_perturbation_radius': str(radius),
        'perturbed_scaled_ward_mass_left': (lpfit.v*n**4).record(),
        'perturbed_scaled_ward_mass_right': (rpfit.v*n**4).record(),
        'perturbed_mass_response_on_whole_bracket': pfit.d.record(),
        'perturbed_scaled_determinant_N9': (pdet.v*n**9).record(),
        'passed': True,
    }


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--period', type=int, required=True)
    parser.add_argument('--lower', type=int, required=True)
    parser.add_argument('--upper', type=int, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args=parser.parse_args()
    result=certify(args.period,args.lower,args.upper)
    own=Path(__file__).read_bytes()
    result['checker_git_blob']=hashlib.sha1(b'blob '+str(len(own)).encode()+b'\0'+own).hexdigest()
    result['arithmetic']='192-bit fixed-denominator integer intervals; rational Machin/Taylor bounds; outward rounding after every operation'
    result['computed_scope']='Complete compact weak-coupling limiting six-channel coefficient, including the original harmonic curvature residue, and conditional C1 stability; no positive-coupling coefficient integral evaluated'
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({key:result[key] for key in (
        'period','separation','root_mass_bracket','entire_bracket_within_fixed_transfer_window',
        'mass_response_on_whole_bracket','scaled_determinant_N9','passed')},indent=2),flush=True)


if __name__ == '__main__':
    main()
