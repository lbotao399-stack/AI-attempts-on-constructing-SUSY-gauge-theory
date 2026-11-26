#!/usr/bin/env python3
"""Exact finite fixture; not a physical Wilson or uniform-cutoff certificate."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import factorial
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
GENERATORS = 8  # Four retained + four original sources, all present.
ONE = {0: Q(1)}

def add(*polynomials):
    ans = {}
    for p in polynomials:
        for mask, value in p.items():
            ans[mask] = ans.get(mask, Q(0)) + value
            if ans[mask] == 0:
                del ans[mask]
    return ans

def scale(p, a):
    return {mask: a * value for mask, value in p.items() if a * value}

def mul(p, q):
    ans = {}
    for left, a in p.items():
        for right, b in q.items():
            if left & right:
                continue
            swaps = sum((right & ((1 << j) - 1)).bit_count()
                        for j in range(GENERATORS) if (left >> j) & 1)
            mask = left | right
            ans[mask] = ans.get(mask, Q(0)) + (-1 if swaps % 2 else 1) * a * b
    return {mask: value for mask, value in ans.items() if value}

def exponential(q):
    ans, power = dict(ONE), dict(ONE)
    for degree in range(1, GENERATORS // 2 + 1):
        power = mul(power, q)
        ans = add(ans, scale(power, Q(1, factorial(degree))))
    assert not mul(power, q)
    return ans

def inverse(a):
    assert a.get(0) == 1
    x = add(a, scale(ONE, -1))
    ans, power = dict(ONE), dict(ONE)
    for degree in range(1, GENERATORS // 2 + 1):
        power = mul(power, x)
        ans = add(ans, scale(power, (-1) ** degree))
    assert mul(ans, a) == ONE
    return ans

def homogeneous(p, degree):
    return {mask: value for mask, value in p.items() if mask.bit_count() == degree}

def expectation(values, probabilities):
    return add(*(scale(value, weight) for value, weight in zip(values, probabilities)))

def fixture(mass):
    states = list(product((-1, 1), repeat=3))
    weights, scores, quadratics, derivatives = [], [], [], []
    for x, y, z in states:
        # All eight positive states remain, with a genuine mass-dependent law.
        factors = [1 + mass * Q(2 + x), 1 + mass * Q(2 + y * z)]
        assert min(factors) > 0
        weight = Q(11 + x + 2 * y + z + x * y) * factors[0] * factors[1]
        score = Q(2 + x) / factors[0] + Q(2 + y * z) / factors[1]
        weights.append(weight)
        scores.append(score)
        quad, deriv = {}, {}
        for i, j in combinations(range(GENERATORS), 2):
            mask = (1 << i) | (1 << j)
            base = Q(29 + 2 * i + j + (i + 1) * x + (j + 1) * y
                     + ((i * j) % 5 + 1) * z + (i + j + 1) * x * y, 31)
            slope = Q(7 + i - j + (i + 2) * x * z + (j + 2) * y * z, 17)
            quad[mask] = base + mass * slope
            deriv[mask] = slope
        assert len(quad) == 28
        quadratics.append(quad)
        derivatives.append(deriv)
    partition = sum(weights)
    probabilities = [w / partition for w in weights]
    score_mean = sum(p * s for p, s in zip(probabilities, scores))
    exponentials = [exponential(q) for q in quadratics]
    averaged = expectation(exponentials, probabilities)
    assert averaged[0] == 1
    mass_derivative = add(
        expectation([mul(dq, e) for dq, e in zip(derivatives, exponentials)], probabilities),
        expectation([scale(e, s) for e, s in zip(exponentials, scores)], probabilities),
        scale(averaged, -score_mean))
    assert mass_derivative.get(0, 0) == 0
    logarithm_derivative = scale(mul(inverse(averaged), mass_derivative), -1)
    quadratic_mean = expectation(quadratics, probabilities)
    derivative_mean = expectation(derivatives, probabilities)
    covariance = add(expectation([mul(q, dq) for q, dq in zip(quadratics, derivatives)], probabilities),
                     scale(mul(quadratic_mean, derivative_mean), -1))
    centered = [add(q, scale(quadratic_mean, -1)) for q in quadratics]
    triple = expectation([scale(mul(q, q), s - score_mean)
                          for q, s in zip(centered, scores)], probabilities)
    predicted = add(scale(covariance, -1), scale(triple, Q(-1, 2)))
    assert predicted == homogeneous(logarithm_derivative, 4)
    assert triple
    omitted_score_error = add(homogeneous(logarithm_derivative, 4), covariance)
    assert omitted_score_error == scale(triple, Q(-1, 2))
    assert omitted_score_error
    original_source_coefficients = [mask for mask in predicted if mask & 0b11110000]
    retained_coefficient = predicted.get(0b00001111, Q(0))
    assert original_source_coefficients and retained_coefficient
    assert any(mask.bit_count() == 8 for mask in averaged)
    # Remove every original-source contact and recompute the exact full density.
    without_contacts = [{mask: c for mask, c in q.items()
                         if (mask & 0b11110000).bit_count() != 2}
                        for q in quadratics]
    altered = expectation([exponential(q) for q in without_contacts], probabilities)
    assert altered != averaged
    # The triple is exactly the same from each of the three centered cuts.
    values_a = [{0: Q(x + 2*y + 3*z + x*z)} for x, y, z in states]
    values_b = [{0: Q(2*x-y+z+x*y)} for x, y, z in states]
    values_c = [{0: s} for s in scores]
    centered_values = []
    for values in (values_a, values_b, values_c):
        mean = expectation(values, probabilities)
        centered_values.append([add(v, scale(mean, -1)) for v in values])
    centered_triple = expectation([mul(mul(a,b),c) for a,b,c in zip(*centered_values)], probabilities)
    for first in range(3):
        other = [j for j in range(3) if j != first]
        selected = (values_a, values_b, values_c)[first]
        products = [mul(a,b) for a,b in zip(centered_values[other[0]], centered_values[other[1]])]
        cut = add(expectation([mul(a,b) for a,b in zip(selected,products)], probabilities),
                  scale(mul(expectation(selected, probabilities), expectation(products,probabilities)), -1))
        assert cut == centered_triple
    def strings(p):
        return {str(mask): str(value) for mask,value in sorted(p.items())}
    digest = hashlib.sha256(json.dumps(strings(predicted),sort_keys=True).encode()).hexdigest()
    return {
        'mass': str(mass), 'states': len(states), 'generators': GENERATORS,
        'complete_quadratic_terms_per_state': 28,
        'averaged_density_nonzero_even_coefficients': len(averaged),
        'quartic_mass_derivative_coefficients': len(predicted),
        'original_source_quartic_coefficients': len(original_source_coefficients),
        'retained_quartic_mass_derivative': str(retained_coefficient),
        'complete_quartic_digest': digest,
        'omit_score_detected': True, 'omit_original_contacts_detected': True,
        'all_three_centered_covariance_cuts': True,
    }

def geometry():
    count = 0
    # Pair rate is q^(2 distance); half-rate tree is q^(tree length).
    for q in (Q(1,4), Q(1,2), Q(2,3), Q(9,10)):
        for a,b,c in product(range(9),repeat=3):
            edges = sorted((a,b,c))
            tree = edges[0] + edges[1]
            cuts = (q**(2*a)+q**(2*b), q**(2*a)+q**(2*c), q**(2*b)+q**(2*c))
            assert min(cuts) <= 2*q**tree
            # The maximal tree product is bounded by the three-tree sum.
            assert q**tree <= q**(a+b)+q**(a+c)+q**(b+c)
            count += 1
    assert Q(16,3)*2*125*3 == 4000
    assert 2*25*3 == 150
    assert 4*3*125*3 == 4500
    return {'rational_three_distance_cases': count, 'full_source_triple_constant': 4000,
            'smooth_direct_pair_constant':150, 'smooth_triple_constant':4500}

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    certificate={
        'scope':'Exact auxiliary finite exterior-algebra and geometric identities; no physical uniformity or B08 certificate.',
        'fixtures':[fixture(mass) for mass in (Q(0),Q(1,7),Q(-1,9))],
        'geometry':geometry(),
        'analytic_uniformity':'Proved separately in actual_marked_quartic.md, under the pinned actual first-block law.'}
    path=ROOT/'actual_marked_quartic_certificate.json'
    if args.write:
        path.write_text(json.dumps(certificate,indent=2,sort_keys=True)+'\n')
    else:
        assert json.loads(path.read_text()) == certificate
    print(json.dumps(certificate,indent=2,sort_keys=True))

if __name__=='__main__':
    main()
