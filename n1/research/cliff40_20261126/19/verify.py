#!/usr/bin/env python3
"""Exact exterior-algebra replay; standard library only, no sampling."""
from fractions import Fraction as F
from math import factorial, comb
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
SOURCE_SHA = 'e071c72aa4c73ff5faa50a160e38365ca1f70cc9'


def mul(a, b):
    out = {}
    for x, cx in a.items():
        for y, cy in b.items():
            if x & y:
                continue
            inversions = sum((y & ((1 << i) - 1)).bit_count()
                             for i in range(12) if (x >> i) & 1)
            z = x | y
            out[z] = out.get(z, F(0)) + (-1)**inversions * cx * cy
    return {k: v for k, v in out.items() if v}


def scale(a, c):
    return {k: c*v for k, v in a.items() if c*v}


def add(a, b):
    out = a.copy()
    for k, v in b.items():
        out[k] = out.get(k, F(0)) + v
    return {k: v for k, v in out.items() if v}


# Twelve actual spin-color generators; C's six signed pairs can be
# permuted to these pairs, with orientation divided by the same Pf(C).
M = {3 << (2*i): F(1) for i in range(6)}
powers = [{0: F(1)}]
for _ in range(8):
    powers.append(mul(powers[-1], M))
assert len(powers[2]) == 15 and all(v == 2 for v in powers[2].values())
assert powers[6] == {(1 << 12)-1: F(factorial(6))}
assert powers[7] == {}
full = (1 << 12)-1
checks, subsets, records = 0, 0, []
for m in [F(-1, 2592), F(0), F(1, 2592)]:
    # Identity links on a degenerate 1^4 torus, AP temporal shift=-I:
    # D_W=m+4 -3 +1=m+2, all four spin and three color entries.
    d = m+2
    vacuum = {}
    for n in range(7):
        vacuum = add(vacuum, scale(powers[n], d**n/F(factorial(n))))
    Z = vacuum[full]
    assert Z == d**6
    coefficients = {}
    for r in range(9):
        for s in range(5):
            degree = r+2*s
            insertion = powers[degree] if degree < len(powers) else {}
            actual = mul(vacuum, insertion).get(full, F(0))/Z/F(factorial(r)*factorial(s))
            expected = (F(factorial(6), factorial(6-degree)*factorial(r)*factorial(s))/d**degree
                        if degree <= 6 else F(0))
            assert actual == expected
            coefficients[f'{r},{s}'] = str(actual)
            checks += 1
    for subset in range(64):
        insertion = {0: F(1)}
        for i in range(6):
            if (subset >> i) & 1:
                insertion = mul(insertion, {3 << (2*i): F(1)})
        assert mul(vacuum, insertion)[full]/Z == d**(-subset.bit_count())
        subsets += 1
    # Quotient recurrence retains every denominator derivative.
    fc = [F(comb(6, r))/d**r if r <= 6 else F(0) for r in range(10)]
    nc = [(r+1)*fc[r+1] for r in range(9)]
    quotient = []
    for r in range(9):
        quotient.append(nc[r]-sum(fc[j]*quotient[r-j] for j in range(1, r+1)))
        assert quotient[r] == 6*(-1)**r/d**(r+1)
    assert nc[1] != quotient[1]  # missing denominator response rejected
    assert F(coefficients['2,0']) != 0  # truncating to 1+tM rejected
    records.append({'m': str(m), 'D_scalar': str(d), 'Z': str(Z),
                    'source_coefficients_t_mass_s_quartic': coefficients,
                    'normalized_M_coefficients_s_zero': list(map(str, quotient))})

# Independent one-mode coherent contact fixture, NOT Wilson physics.
# Exact source map for P=barpsi psi: F[P]=-diag(1,0), F=diag(b,1).
b, nt = F(3), 4
z = b**nt+1
exact_linear = -b**(nt-1)/z
naive_quadratic = b**(nt-2)/(2*z)
assert exact_linear == F(-27,82)
assert naive_quadratic == F(9,164) and naive_quadratic != 0
# P^2=0 in the original exterior algebra: exact quadratic coefficient 0.
assert mul({3:F(1)}, {3:F(1)}) == {}

sources = [
 'n1/research/stage25_20261124/source_transfer_theorem.md',
 'n1/research/team_20261124/c14/canonical_source_metric_20261125/proof.md',
 'n1/research/stage30_20261124/wilson/ward/current_and_ward.md',
 'n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md',
 'n1/research/intrinsic_covariance_20261125/local_mass_sources.md',
]
receipt = {
 'source_sha': SOURCE_SHA,
 'command': 'python3 -I -B n1/research/cliff40_20261126/19/verify.py',
 'source_sha256': {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
 'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'proof_sha256': hashlib.sha256((HERE/'proof.md').read_bytes()).hexdigest(),
 'exact_arithmetic': 'Python standard-library Fraction; no floating point',
 'full_12_generator_mass_quartic_coefficients': checks,
 'full_pair_subset_coefficients': subsets,
 'mass_quotient_coefficients': 27,
 'negative_controls': {'discard_mass_collisions': 'rejected',
                       'omit_denominator_response': 'rejected',
                       'exponentiate_mapped_coincident_insertion': 'rejected'},
 'one_mode_contact': {'exact_linear':str(exact_linear), 'exact_quadratic':'0',
                      'false_quadratic':str(naive_quadratic)},
 'fixtures': records,
 'scope': 'Finite algebra checks only. One-site flat thermal Wilson fixture is not the gauge-integrated theorem or a C14 counterexample.',
 'status': 'PASS',
}
(HERE/'receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(f'PASS: {checks} full-spin/color mass/quartic coefficients; {subsets} subset coefficients; 27 normalized quotient coefficients; 3 negative controls.')
print('Finite fixture only; analytic theorem and physical-resolution limitations are in proof.md.')
