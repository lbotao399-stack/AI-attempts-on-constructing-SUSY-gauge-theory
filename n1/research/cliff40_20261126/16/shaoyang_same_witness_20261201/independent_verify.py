#!/usr/bin/env python3
"""Independent P12 review replay, /root/scope_reviewer, GPT-6 Astra Pro.

Finite exact CPU tests only. This is internal AI review, not formal/external
certification. The analytic arguments remain necessary. Use on the authorized
RDC device with an explicit science packet path and optional expected Git SHA.
"""
from __future__ import annotations

import argparse
import copy
from dataclasses import dataclass
from fractions import Fraction as F
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import random
import subprocess


def ensure(ok, reason):
    if not ok:
        raise AssertionError(reason)


def avg(weights, values):
    return sum((a*b for a, b in zip(weights, values)), F(0))


@dataclass(frozen=True)
class Gaussian:
    re: F
    im: F = F(0)

    @staticmethod
    def of(x):
        return x if isinstance(x, Gaussian) else Gaussian(F(x))

    def __add__(self, x):
        x = self.of(x)
        return Gaussian(self.re+x.re, self.im+x.im)

    __radd__ = __add__

    def __neg__(self):
        return Gaussian(-self.re, -self.im)

    def __sub__(self, x):
        return self + (-self.of(x))

    def __rsub__(self, x):
        return self.of(x) + (-self)

    def __mul__(self, x):
        x = self.of(x)
        return Gaussian(self.re*x.re-self.im*x.im,
                        self.re*x.im+self.im*x.re)

    __rmul__ = __mul__


def covariance_replay(w):
    # A three-state directed cycle is deliberately not an exchangeable coupling.
    q = [F(1, 3)]*3
    rng = random.Random(12020261201)
    count = 0
    for mix in [F(0), F(1, 5), F(1, 2), F(1)]:
        pi = [[mix*(F(1, 3) if j == (i+1) % 3 else 0)+(1-mix)/9
               for j in range(3)] for i in range(3)]
        for _ in range(30):
            vectors = [[Gaussian(F(rng.randrange(-8, 9), 7),
                                 F(rng.randrange(-8, 9), 5))
                        for _ in range(3)] for _ in range(4)]
            x1, x2, y1, y2 = vectors
            direct = avg(q, x1)*avg(q, y2)-avg(q, x2)*avg(q, y1)
            result = w.corrected_wedge(q, pi, *vectors)
            ensure(result['corrected'] == direct, 'nonexchangeable bilinear covariance')
            count += 1
    # Real parts taken before multiplication erase this exact positive term.
    i = Gaussian(F(0), F(1))
    ensure((i*(-i)).re == 1 and i.re*(-i).re == 0, 'complex sign fixture')
    return {'three_state_nonsymmetric_complex_cases': count}


def source_replay(w):
    pc = [F(1, 2), F(2), F(3, 2)]
    bases = [[F(1), F(1), F(1)], [F(3), F(1), F(2)],
             [F(1), F(4), F(2)], [F(5), F(2), F(1)]]
    ratios, weighted, reference = 0, 0, 0
    for gamma, target in itertools.product(bases, repeat=2):
        zc, zct = avg(gamma, pc), avg(target, pc)
        nu = [gamma[j]*pc[j]/zc for j in range(3)]
        mu = [target[j]*pc[j]/zct for j in range(3)]
        rn = [mu[j]/nu[j] for j in range(3)]
        q = [x/sum(gamma) for x in gamma]
        for coeffs in itertools.product([-3, -1, 0, 1, 4], repeat=3):
            p = [F(x, 16) for x in coeffs]
            envelope = [max(abs(x), F(1, 4)) for x in p]
            a = avg(nu, [abs(p[j])/pc[j] for j in range(3)])
            s = avg(nu, [(envelope[j]-abs(p[j]))/pc[j] for j in range(3)])
            b = 2*avg(nu, [max(-p[j], F(0))/pc[j] for j in range(3)])
            z_actual = avg(target, p)
            num_actual = avg(target, envelope)
            # This conversion is harmless even with nonconstant comparator.
            for f in (p, envelope):
                ensure(avg(nu, [f[j]/pc[j] for j in range(3)]) ==
                       sum(gamma)/zc*avg(q, f), 'compensated reference change')
                reference += 1
            for a0, s0, b0 in ((a, s, b), (a*F(7, 8), s+F(1, 64), b+F(1, 256))):
                lower = min(rn)*a0-(min(rn)+max(rn))*b0/2
                if lower > 0:
                    computed = w.density_transfer(a0, s0, b0, min(rn), max(rn))
                    ensure(z_actual > 0, 'certified signed partition must be positive')
                    ensure(z_actual/zct >= computed['denominator_lower'], 'denominator bound')
                    ensure(num_actual/z_actual <= computed['ratio_upper'], 'source ratio transfer')
                    ratios += 1
                dp = sum(abs(p[j])*abs(target[j]-gamma[j]) for j in range(3))/zc
                dm = sum(envelope[j]*abs(target[j]-gamma[j]) for j in range(3))/zc
                if a0-b0 > dp:
                    bound = w.weighted_transfer(a0, s0, b0, dp, dm)
                    ensure(z_actual > 0 and num_actual/z_actual <= bound, 'weighted comparison')
                    weighted += 1
    return {'three_state_density_cases': ratios, 'weighted_base_measure_cases': weighted,
            'nonconstant_reference_identities': reference}


def mul_exterior(left, right):
    """Tuple-index exterior product, separate from author's bit-mask algorithm."""
    out = {}
    for a, av in left.items():
        for b, bv in right.items():
            if set(a) & set(b):
                continue
            sign = (-1)**sum(x > y for x in a for y in b)
            term = tuple(sorted(a+b))
            out[term] = out.get(term, F(0))+sign*av*bv
    return {key: value for key, value in out.items() if value}


def berezin_product(p, f=None):
    # Each quadratic is decomposable; even quadratics commute, so exp is the
    # product of (1+term). xi indices 0,1 precede eta 2,3 and chi 4,5.
    poly = {(): F(1)}
    factors = [{(): F(1), (0, 1): p},
               {(): F(1), (0, 2): F(-1)},
               {(): F(1), (1, 3): F(1)}]
    if f is not None:
        factors.append({(): F(1), (4, 5): f})
    for factor in factors:
        poly = mul_exterior(poly, factor)
    return {monomial[2:]: coefficient for monomial, coefficient in poly.items()
            if monomial[:2] == (0, 1)}


def finite_polynomials():
    d = F(1, 2592)
    n = 0
    for p in [-d, F(0), d, F(1, 4)]:
        result = berezin_product(p)
        expected = {(): p, (2, 3): F(1)}
        ensure(result == {k: v for k, v in expected.items() if v}, 'saturated pair polynomial')
        n += 1
    for m in [-d, -d/2, -d/4, F(0), d]:
        polys = []
        for offset in [d/4, 3*d/4]:
            f = m+offset
            poly = berezin_product(F(1), f)
            expected = {(): F(1), (2, 3): F(1), (4, 5): f, (2, 3, 4, 5): f}
            ensure(poly == {k: v for k, v in expected.items() if v}, 'terminal contacts')
            ensure(max(F(1, 2)**len(k)*abs(v) for k, v in poly.items()) == 1,
                   'terminal whole-source envelope')
            polys.append(poly)
            n += 1
        integrated = (polys[0].get((4, 5), 0)+polys[1].get((4, 5), 0))/2
        ensure(integrated == m+d/2, 'integrated scalar coefficient')
    ensure((-d/4+d/2) == d/4, 'nonzero integrated residual')
    nu, mu = [F(3, 4), F(1, 4)], [F(1, 4), F(3, 4)]
    p, envelope = [F(1, 4), F(0)], [F(1, 4)]*2
    ensure(avg(nu, envelope)/avg(nu, p) == F(4, 3), 'first source ratio')
    ensure(avg(mu, envelope)/avg(mu, p) == 4, 'changed source ratio')
    return {'tuple_exterior_polynomials': n, 'minimality': 'analytic atom/pair count, not enumeration'}


def independent_log_bounds(n, terms=80):
    # Telescoping log n = sum_{j=1}^{n-1} log((j+1)/j), not power-of-two
    # reduction. Each term uses t=1/(2j+1); positive series gives a proof.
    lower = upper = F(0)
    for j in range(1, n):
        t = F(1, 2*j+1)
        part = 2*sum((t**(2*k+1)/F(2*k+1) for k in range(terms)), F(0))
        tail = 2*t**(2*terms+1)/(F(2*terms+1)*(1-t*t))
        lower += part
        upper += part+tail
    return lower, upper


def windows(w):
    d, c = F(1, 2592), F(3, 25)
    n = 0
    for ell, alo, ahi, K, error in itertools.product(
            [F(1), F(6), F(100), F(400), F(1000)],
            [F(0), F(1, 10000), F(1, 10)],
            [F(1, 1000), F(1, 10), F(1, 2)],
            [F(1, 2), F(1), F(3)], [F(0), F(1, 10000)]):
        if alo > ahi:
            continue
        lo, hi = -ahi*K/ell-error, -alo*K/ell+error
        left = max(-d, -c/ell)
        out = w.mass_window(alo, ahi, K, ell, error)['status']
        ensure((out == 'contained') == (left <= lo and hi <= d), 'interval inclusion iff')
        ensure((out == 'strictly_below') == (hi < left), 'interval exclusion iff')
        n += 1
    # Exact independently decomposed logarithms, small n to bound rational size.
    log_cases = 0
    for N in [2, 3, 4, 9, 16, 27]:
        lo, hi = independent_log_bounds(N)
        author_lo, author_hi = w.log_bounds(N)
        ensure(author_lo <= hi and lo <= author_hi, 'independent log enclosures disagree')
        for a in [F(1, 100000), F(1, 100), F(1)]:
            status = w.certified_mass_window(N, a, a, 1, 0)['status']
            if status == 'contained':
                ensure(a <= d*lo and a <= c, 'certified inclusion disagrees with independent bounds')
            elif status == 'strictly_below':
                ensure(a > min(d*hi, c), 'certified exclusion disagrees with independent bounds')
            log_cases += 1
    # New inherited-law corollary: exact sufficient inequalities, not a numeric
    # evaluation of alpha_k(rho). Their existential input is reviewed on paper.
    eta, alpha, ell = F(1, 100), F(1, 5), F(1000)
    error = eta/ell
    ensure(alpha >= c+2*eta and (alpha+eta)/ell <= d, 'corollary premises')
    ensure(-alpha/ell-error >= -d and -alpha/ell+error < -c/ell,
           'fixed-stiffness window separation')
    return {'exact_mass_interval_cases': n, 'independent_log_tests': log_cases,
            'stiffness_corollary_arithmetic': True}


def candidate_adversary(w, packet):
    base = json.loads((packet/'finite_candidate.json').read_text())
    initial = w.check_candidate(base)
    ensure(initial['status'] == 'PASS_CONDITIONAL_INTAKE' and
           not initial['scientific_acceptance'] and not initial['physical_estimates_computed'],
           'baseline scope')
    rejected = 0

    def expect_reject(data, reason):
        nonlocal rejected
        try:
            w.check_candidate(data)
        except (ValueError, TypeError, KeyError, ZeroDivisionError):
            rejected += 1
            return
        raise AssertionError('accepted invalid candidate: '+reason)

    for key in base['domain']:
        if key in ('radius', 'mass_interval'):
            continue
        for bad in [None, '', '  ', False, 0, [], {}]:
            data = copy.deepcopy(base)
            data['domain'][key] = bad
            for role in ('endpoints', 'denominator', 'sources'):
                data[role]['domain'][key] = bad
            expect_reject(data, 'shared invalid identity '+key)
    for key in base['hypotheses']:
        for bad in [None, '', '  ', False, 0, [], {}]:
            data = copy.deepcopy(base)
            data['hypotheses'][key] = bad
            expect_reject(data, 'invalid analytic hypothesis '+key)
        data = copy.deepcopy(base)
        del data['hypotheses'][key]
        expect_reject(data, 'missing analytic hypothesis '+key)
    for role in ('endpoints', 'denominator', 'sources'):
        data = copy.deepcopy(base)
        del data[role]
        expect_reject(data, 'missing supplier '+role)
        data = copy.deepcopy(base)
        data[role]['domain']['temporal_boundary'] = 'different-boundary'
        expect_reject(data, 'mismatched time boundary '+role)
    for key in ('a_lower', 's_upper', 'b_upper'):
        for bad in [None, True, 0.1, 'NaN', '1/0']:
            data = copy.deepcopy(base)
            data['sources'][key] = bad
            expect_reject(data, 'inexact/missing source bound '+key)
    for key, bad in [('scope', 'physical_theorem')]:
        data = copy.deepcopy(base)
        data[key] = bad
        expect_reject(data, key)
    for role, key, bad in [
            ('endpoints', 'left', ['0', '1']),
            ('endpoints', 'quantity', 'absolute_P'),
            ('denominator', 'coverage', 'sampled_zeros'),
            ('sources', 'coverage', 'one_conditional_zero'),
            ('sources', 'b_upper', base['sources']['a_lower']),
            ('denominator', 'error', '1'),
            ('denominator', 'current', 'truncated_E_q_a2')]:
        data = copy.deepcopy(base)
        data[role][key] = bad
        expect_reject(data, role+'/'+key)
    # Do not mistake semantic declarations for machine-verified proofs.
    placeholders = []
    for location in ['base_law', 'continuous_original_numerator']:
        data = copy.deepcopy(base)
        if location == 'base_law':
            data['domain'][location] = 'unknown'
            for role in ('endpoints', 'denominator', 'sources'):
                data[role]['domain'][location] = 'unknown'
        else:
            data['hypotheses'][location] = 'unknown'
        try:
            w.check_candidate(data)
        except (ValueError, TypeError, KeyError):
            continue
        placeholders.append(location)
    actual = w.check_actual(packet/'actual_inputs.json')
    ensure(actual['status'] == 'REJECT_INTAKE' and not actual['scientific_acceptance'],
           'current physical inputs must be rejected')
    return {'rejected_adversarial_candidates': rejected,
            'literal_unknown_placeholders_accepted': placeholders,
            'actual_input_reasons': len(actual['reasons']),
            'declared_hypotheses_are_not_validated_proofs': True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packet', type=Path)
    parser.add_argument('--expected-commit')
    args = parser.parse_args()
    packet = args.packet.resolve()
    spec = importlib.util.spec_from_file_location('p12_independently_reviewed', packet/'witness.py')
    w = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(w)
    commit = subprocess.check_output(['git', '-C', str(packet), 'rev-parse', 'HEAD'], text=True).strip()
    if args.expected_commit:
        ensure(commit == args.expected_commit, 'wrong science commit')
        subprocess.run(['git', '-C', str(packet), 'diff', '--exit-code', commit, '--', '.'],
                       check=True, stdout=subprocess.PIPE)
    hashes = {name: hashlib.sha256((packet/name).read_bytes()).hexdigest()
              for name in ('PROOF.md', 'witness.py', 'verify.py', 'actual_inputs.json',
                           'finite_candidate.json', 'README.md')}
    result = {'reviewer': '/root/scope_reviewer — OpenAI ChatGPT, GPT-6 Astra Pro',
              'classification': 'distinct internal AI review; finite exact CPU checks',
              'science_commit': commit, 'sha256': hashes,
              'covariance': covariance_replay(w), 'source_transport': source_replay(w),
              'finite_algebra': finite_polynomials(), 'mass_windows': windows(w),
              'adversarial_intake': candidate_adversary(w, packet),
              'physical_integration': False, 'GPU': False, 'formal_verification': False,
              'status': 'PASS'}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
