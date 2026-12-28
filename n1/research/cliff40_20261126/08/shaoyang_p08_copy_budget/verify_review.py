"""Distinct AI review controls, authored by /root/scope_review.

Finite normalized factor graphs and rational budget algebra only;
not physical SU(2) integration, a Lean proof, or an all-scale test.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial


def kernel(site_prob, edge_values):
    n = len(site_prob)
    result = F(0)
    for tags in product([0, 1], repeat=n):
        term = F(1)
        for i, tag in enumerate(tags):
            term *= site_prob[i] if tag else 1-site_prob[i]
        for i, values in enumerate(edge_values):
            term *= values[2*tags[i]+tags[(i+1) % n]]
        result += term
    return result


tag_checks = 0
for n in range(3, 9):
    for seed in range(13):
        prob = [F((i+seed) % 5, 4) for i in range(n)]
        edge = [[F(1+(i+2*j+seed) % 9, 9) for j in range(4)]
                for i in range(n)]
        changed_prob = prob[:]
        changed_prob[1] = 1-prob[1]
        changed_edge = [v[:] for v in edge]
        # Two incident edges are the complete B(A) on this ring.
        for i in [0, 1]:
            changed_edge[i] = [F(1+(3*i+j+2*seed) % 9, 9)
                               for j in range(4)]
        old = kernel(prob, edge)
        new = kernel(changed_prob, changed_edge)
        assert old > 0 and new > 0
        assert F(1, 81) <= new/old <= 81
        tag_checks += 1

# A zero tag mass is allowed. Omitting one affected boundary edge loses a factor.
old_edges = [[F(1, 9)]*4, [F(1, 9)]*4, [F(1)]*4]
new_edges = [[F(1)]*4 for _ in range(3)]
old = kernel([F(0), F(0), F(1)], old_edges)
new = kernel([F(0), F(1), F(1)], new_edges)
assert new/old == 81 > 9
tag_checks += 1

# New normalization bound and exact-copy difference: u denotes exp(t)>1.
copy_checks = 0
for p in [F(1, 100), F(1, 5), F(1, 2), F(4, 5), F(99, 100)]:
    for u in [F(11, 10), F(2), F(10), F(1000)]:
        body = 1-p+p*u
        normalized_delta = u/body-1
        formula = (1-p)*(u-1)/body
        assert normalized_delta == formula > 0
        assert normalized_delta < (1-p)/p
        # This bound checks the saturation induced by the genuine copy denominator.
        assert normalized_delta < u-1
        copy_checks += 1

# Rational derivation of the canonical replacement for #142's displayed 4/3.
budget_checks = 0
for eta in [F(1, 4), F(1, 8), F(1, 16), F(1, 64)]:
    for bvol in [1, 81, 625]:
        for q in [F(0), F(1, 4), F(1, 2)]:
            c_marked, gamma = eta/16, eta/32
            lam = 2*c_marked+2*gamma/(1-q)
            delta_prime = 16*bvol*eta
            assert lam <= eta/4 <= F(1, 16)
            eta_upper = lam/(1-lam)
            q_upper = 4*bvol*eta_upper/delta_prime
            assert eta_upper <= 4*eta/15
            assert q_upper <= F(1, 15)
            assert eta_upper/(1-q_upper) <= 2*eta/7
            budget_checks += 1

# Every finite factorial truncation has the required convex slope bound.
for lam in [F(1, 16), F(1, 4), F(1), F(3)]:
    for fraction in [F(0), F(1, 10), F(1, 2), F(1)]:
        z = fraction*lam
        for cutoff in [1, 2, 7, 16]:
            lhs = sum(z**n/F(factorial(n)) for n in range(1, cutoff+1))
            rhs = fraction*sum(lam**n/F(factorial(n))
                               for n in range(1, cutoff+1))
            assert lhs <= rhs
            budget_checks += 1

print(f'PASS independent review: {tag_checks} exact local-tag comparisons; '
      f'{copy_checks} normalized-copy controls; {budget_checks} budget controls')
print('Negative control: ignoring one incident kernel edge understates 81 as 9.')
print('Scope: normalized finite factor graphs and rational algebra; '
      'analytic physical theorem and imports reviewed separately.')
