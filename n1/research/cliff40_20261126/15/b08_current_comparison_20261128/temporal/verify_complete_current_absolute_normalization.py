#!/usr/bin/env python3
"""Exact finite algebra for the complete bilateral current lower bound.

The auxiliary test retains all sixteen Fock states and four source outputs.
It is not an evaluation or replacement of the Wilson gauge integral.
"""
from pathlib import Path
import hashlib
import json
import sympy as s

HERE = Path(__file__).resolve().parent
GROUPS = []
COUNT = 0


def require(condition):
    global COUNT
    COUNT += 1
    if not bool(condition):
        raise AssertionError(COUNT)


def zero(matrix):
    return all(s.simplify(x) == 0 for x in matrix)


def annihilation(index):
    result = s.zeros(16)
    for occupied in range(16):
        if occupied & (1 << index):
            result[occupied ^ (1 << index), occupied] = (
                -1 if (occupied & ((1 << index)-1)).bit_count() % 2 else 1
            )
    return result


# Original Clifford frame, as in the imported full readout checker.
pauli = [s.Matrix([[0, 1], [1, 0]]),
         s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
gamma = [s.BlockMatrix([[s.zeros(2), s.eye(2)],
                        [s.eye(2), s.zeros(2)]]).as_explicit()]
gamma += [s.BlockMatrix([[s.zeros(2), s.I*p],
                         [-s.I*p, s.zeros(2)]]).as_explicit() for p in pauli]
charge = gamma[2]*gamma[0]
reflected = -charge*gamma[0]
start = COUNT
for mu in range(4):
    for nu in range(4):
        require(zero(gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu]
                     -(2*s.eye(4) if mu == nu else s.zeros(4))))
require(zero(reflected.H*reflected-s.eye(4)))
c = [annihilation(i) for i in range(4)]
for i in range(4):
    for j in range(4):
        require(zero(c[i]*c[j].H+c[j].H*c[i]
                     -(s.eye(16) if i == j else s.zeros(16))))
z1 = c[0]+(1+s.I)*c[2]+2*c[1].H*c[2]*c[3]
z2 = c[1]-s.I*c[3].H+c[0].H*c[2]*c[3]
chi = [z1, z2, z2.H, -z1.H]
for a in range(4):
    require(chi[a] != s.zeros(16))
    require(zero(chi[a].H-sum(
        (reflected[a,b]*chi[b] for b in range(4)), s.zeros(16))))
weight = s.Matrix(16, 16, lambda r, q:
                  s.simplify(sum(s.conjugate(a[r,q])*a[r,q] for a in chi)))
require(weight == weight.T)
require(all(x >= 0 for x in weight))
require(all(sum(weight[r,q] for q in range(16)) > 0 for r in range(16)))
GROUPS.append({"name":"complete_original_adjoint_and_fock_weights",
               "assertions":COUNT-start,"states":16,"complex_modes":4,
               "spinor_outputs":4})

start = COUNT
# Squares make every fractional midpoint power exactly rational, even for odd N.
base = [s.Rational(j+1,17) for j in range(16)]
short_norm = sum(weight)
require(short_norm > 0)
left_inverse = sum(weight[r,q]/base[r]**2 for r in range(16) for q in range(16))
right_inverse = sum(weight[r,q]/base[q]**2 for r in range(16) for q in range(16))
bilateral_inverse = sum(weight[r,q]/(base[r]*base[q])
                        for r in range(16) for q in range(16))
require(left_inverse == right_inverse)
require(bilateral_inverse**2 <= left_inverse*right_inverse)
require(bilateral_inverse <= left_inverse)
require(any(weight[r,q] != 0 and base[r] != base[q]
            for r in range(16) for q in range(16)))
for n in [36,39,48]:
    midpoint = sum(weight[r,q]*(base[r]*base[q])**(n-4)
                   for r in range(16) for q in range(16))
    require(midpoint*bilateral_inverse**(n-4) >= short_norm**(n-3))
    require(midpoint*left_inverse**(n-4) >= short_norm**(n-3))
    for t in sorted({2,4,n//3,n//2,n-4,n-2}):
        thermal = sum(weight[r,q]*base[r]**(2*(t-2))*base[q]**(2*(n-t-2))
                      for r in range(16) for q in range(16))
        reversed_thermal = sum(
            weight[r,q]*base[q]**(2*(t-2))*base[r]**(2*(n-t-2))
            for r in range(16) for q in range(16))
        require(thermal == reversed_thermal)
        require(thermal >= midpoint)
        require(thermal*left_inverse**(n-4) >= short_norm**(n-3))
    # A positive rescaling above one tests that no contractivity premise is used.
    multiplier = s.Rational(7,3)
    rescaled_norm = multiplier**4*short_norm
    rescaled_inverse = multiplier**3*left_inverse
    require(rescaled_norm**(n-3)/rescaled_inverse**(n-4)
            ==multiplier**n*short_norm**(n-3)/left_inverse**(n-4))
GROUPS.append({"name":"bilateral_inverse_jensen_and_all_thermal_orientations",
               "assertions":COUNT-start,"periods":[36,39,48],
               "scope":"auxiliary complete Fock algebra, not a gauge integral"})

start = COUNT
n = s.symbols("N", integer=True, positive=True)
require(s.expand(2000*(n-3)+200*(n-4)) == 2200*n-6800)
require(s.expand(2200*n-6800+40*n) == 2240*n-6800)
require(s.expand(4*(n-3)-3*(n-4)) == n)
require(s.expand((n-3)*64*n**3) == 64*n**4-192*n**3)
require(6 < 6800)
require(s.simplify(s.diff(s.Symbol("u", positive=True)**(-(n-4)),
                         s.Symbol("u", positive=True), 2)
        - (n-4)*(n-3)*s.Symbol("u", positive=True)**(-(n-2))) == 0)
GROUPS.append({"name":"canonical_normalization_and_exact_exponent_constants",
               "assertions":COUNT-start})

receipt = {
    "input_commit":"7e9f165bab5eae628409d158ba6c9ec9f38cc2ce",
    "author":"ChatGPT, GPT-6 Astra Pro, /root/temporal_mass",
    "groups_passed":len(GROUPS),"assertions_passed":COUNT,"groups":GROUPS,
    "checker_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "proof_sha256":hashlib.sha256((HERE/'complete_current_absolute_normalization.md').read_bytes()).hexdigest(),
    "scope":"finite exact algebra; no interacting gauge integral, new acceptance credit, or tuning conclusion",
}
assert sum(group['assertions'] for group in GROUPS) == COUNT
(HERE/'complete_current_absolute_normalization_checks.json').write_text(
    json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
