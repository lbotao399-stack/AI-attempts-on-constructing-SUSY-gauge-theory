#!/usr/bin/env python3
"""Exact checks of scalar absorption in the unchanged electric equation.

Free-algebra checks keep each operator order. Bessel enclosures use rational
positive series and geometric tails. These tests evaluate no Wilson integral.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sympy as s

HERE = Path(__file__).resolve().parent
groups = []
count = 0


def require(condition):
    global count
    count += 1
    if not bool(condition):
        raise AssertionError(count)


def group(name, start, **scope):
    groups.append(dict(name=name, assertions=count-start, **scope))


start = count
c1, c2, t1, t2, s1, s2, f = s.symbols('c1 c2 t1 t2 s1 s2 f', nonzero=True)
den = c1*t2-c2*t1
num = s2*t1-s1*t2
require(s.cancel((s2*f*t1-s1*f*t2)/(c1*f*t2-c2*f*t1)-num/den) == 0)
require(s.expand((c1*f*t2-c2*f*t1)-f*den) == 0)
require(s.expand((s2*f*t1-s1*f*t2)-f*num) == 0)
require(s.cancel(f*(s1*c2-s2*c1)/(c1*f*t2-c2*f*t1)
                 -(s1*c2-s2*c1)/den) == 0)
x = s.symbols('x')
P, D, F = [s.Function(name)(x) for name in ['P', 'D', 'F']]
for order in range(1, 5):
    require(s.simplify(s.diff(F*P/(F*D), x, order)
                       -s.diff(P/D, x, order)) == 0)
# Parameter-dependent scalar factors are differentiated on both sides.
require(s.simplify(((s.diff(F*P, x)*F*D-F*P*s.diff(F*D, x))
                    /(F*D)**2)
                  -(s.diff(P, x)*D-P*s.diff(D, x))/D**2) == 0)
group('original_mass_mixing_and_parameter_derivatives', start,
      scope='exact rational identities on the original regular domain')


def add(*polys):
    out = {}
    for poly in polys:
        for word, value in poly.items():
            out[word] = out.get(word, 0)+value
    return {word: value for word, value in out.items() if value != 0}


def scale(a, poly):
    return {word: a*value for word, value in poly.items() if a*value != 0}


def mul(left, right):
    out = {}
    for a, x0 in left.items():
        for b, y0 in right.items():
            word = a+b
            out[word] = out.get(word, 0)+x0*y0
    return out


def atom(name):
    return {(name,): Fraction(1)}


def comm(a, b):
    return add(mul(a, b), scale(-1, mul(b, a)))


def anti(a, b):
    return add(mul(a, b), mul(b, a))


start = count
# This directly checks subtraction of the common score in both complete
# endpoint pairs. Here M is the entire coefficient v F_kappa[lambda].
M = atom('complete_density_and_source')
I = {(): Fraction(1)}
for side in ['outgoing_L', 'incoming_R']:
    H = atom(side)
    Q = atom('centered_score_'+side)
    for center in [Fraction(-2), Fraction(-1, 7), Fraction(3, 11)]:
        full = add(Q, scale(center, I))
        before = add(mul(mul(full, M), H), mul(mul(H, M), full))
        after = add(mul(mul(Q, M), H), mul(mul(H, M), Q),
                    scale(center, anti(H, M)))
        require(before == after)
# Retained source derivative is a commutator, not zero.
require(comm(atom('outgoing_L'), M) != {})
require(comm(atom('incoming_R'), M) != {})
beta, score, electric = s.symbols('beta score electric', nonzero=True)
linear, derivative, centered, epsilon = s.symbols(
    'linear derivative centered epsilon', commutative=False)
remaining = linear+derivative+centered+epsilon
require(s.expand((1+1/beta+score)*electric-remaining
                 -(electric-remaining+(1/beta+score)*electric)) == 0)
group('complete_two_endpoint_score_centering', start,
      scope='ordered algebra retaining the complete density coefficient')


def bessel_interval(n, beta0, precision_bits=180):
    term = (beta0/2)**n/Fraction(s.factorial(n))
    total = term
    k = 0
    while True:
        ratio = beta0**2/(4*(k+1)*(n+k+1))
        next_term = term*ratio
        if ratio < 1:
            tail = next_term/(1-ratio)
            if tail <= total/Fraction(2)**precision_bits:
                return total, total+tail, k+1
        total += next_term
        term = next_term
        k += 1


start = count
certificates = []
for beta0 in [Fraction(1, 16), Fraction(1, 4), Fraction(1), Fraction(2),
              Fraction(4), Fraction(5), Fraction(8), Fraction(16),
              Fraction(32), Fraction(64)]:
    lo1, hi1, k1 = bessel_interval(1, beta0)
    lo2, hi2, k2 = bessel_interval(2, beta0)
    ratio_lo, ratio_hi = lo2/hi1, hi2/lo1
    scalar_lo, scalar_hi = ratio_lo+1/beta0, ratio_hi+1/beta0
    require(0 < ratio_lo <= ratio_hi < 1)
    require(scalar_lo > 0)
    if beta0 >= 4:
        require(scalar_lo >= 1-1/beta0)
        require(scalar_hi <= 1+1/beta0)
        require(Fraction(3, 4) <= scalar_lo <= scalar_hi <= Fraction(5, 4))
        require(Fraction(4, 5) <= 1/scalar_hi <= 1/scalar_lo <= Fraction(4, 3))
        require(max(abs(1/scalar_lo-1), abs(1/scalar_hi-1)) <= 4/(3*beta0))
    certificates.append(dict(beta=str(beta0), terms_I1=k1, terms_I2=k2,
                             scalar_lower=str(scalar_lo), scalar_upper=str(scalar_hi)))
# Exact coefficient identity dI1/dbeta - I1/beta = I2: the kth nonzero
# term on the left matches the (k-1)th term on the right.
for k in range(1, 65):
    require(Fraction(2*k, 2**(1+2*k)*s.factorial(k)*s.factorial(k+1))
            == Fraction(1, 2**(2*k)*s.factorial(k-1)*s.factorial(k+1)))
group('rigorous_complete_bessel_series_and_positive_scalar', start,
      beta_points=10, series_identity_coefficients=64,
      scope='rational finite enclosures; all-beta proof is in the manuscript')


receipt = {
    'input_commit': '7e9f165bab5eae628409d158ba6c9ec9f38cc2ce',
    'author': 'ChatGPT, GPT-6 Astra Pro, /root',
    'groups_passed': len(groups), 'assertions_passed': count,
    'groups': groups, 'bessel_certificates': certificates,
    'checker_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'proof_sha256': hashlib.sha256((HERE/'exact_electric_scalar_absorption.md').read_bytes()).hexdigest(),
    'scope': 'exact absorption and source-order algebra, not a physical integral, sign or tuning theorem',
}
assert sum(g['assertions'] for g in groups) == count
(HERE/'exact_electric_scalar_absorption_checks.json').write_text(
    json.dumps(receipt, indent=2)+'\n')
print(json.dumps({k: receipt[k] for k in ['groups_passed', 'assertions_passed', 'proof_sha256']}))
