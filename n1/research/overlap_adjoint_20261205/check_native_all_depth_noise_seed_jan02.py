#!/usr/bin/env python3
"""Diagnostic replay for actual SU(2) radial tails and adaptive normalized histories."""
from fractions import Fraction as F
from itertools import product
import mpmath as mp

mp.mp.dps = 45
C = 3 * mp.e * mp.sqrt(mp.pi)

def moment(a, lower, c=0):
    # q=lower+(2-lower)sin^2(theta) avoids integration endpoint singularity.
    lower = mp.mpf(lower)
    if lower >= 2:
        return mp.mpf(0)
    # scale the exponential decay from q=lower; quadrature breakpoints in v.
    rate = a - c
    if rate <= 1:
        return mp.quad(lambda q: mp.sqrt(q*(2-q))*mp.exp(-rate*q),
                       [lower, (lower+2)/2, 2])
    hi = (2-lower)*rate
    pts = [mp.mpf(0)] + [mp.mpf(k) for k in (1, 4, 16, 64, 256) if k < hi] + [hi]
    return mp.exp(-rate*lower)/rate * mp.quad(
        lambda v: mp.sqrt(max(0, (lower+v/rate)*(2-lower-v/rate)))*mp.exp(-v), pts)

n = 0
for av in ("0", ".01", ".3", "1", "2", "10", "100", "10000"):
    a = mp.mpf(av)
    z = moment(a, 0)
    assert moment(a/2, 0)/z <= C
    for d in map(mp.mpf, ("0", ".05", ".2", ".5", "1", "1.8", "2", "2.2")):
        for tilt in [mp.mpf(0), a/8, a/4]:
            tail = moment(a, d*d/2, tilt)/z
            exponent = a*d*d/(4 if tilt == 0 else 8)
            assert tail <= C*mp.exp(-exponent)
            n += 1

# Exact finite-group replay: C4 subgroup of SU(2), heterogeneous rational
# central probabilities. Predictors/adaptive shared tags depend on previous
# outcomes, and the first-step microscopic weights are not normalized.
weights = [(F(7,12),F(1,6),F(1,12),F(1,6)),
           (F(2,5),F(1,5),F(1,5),F(1,5)),
           (F(1,2),F(1,8),F(1,4),F(1,8))]
mic_weight = [F(0),F(13,5),F(7,3),F(19,11)]
joint = {}
adaptive = F(0)
target = tuple((0, 1, 2) if b == 0 else (1, 3) for b in range(2))
p2 = sum(weights[2][h] for h in target[1])
for u in range(4):
    for tag0 in range(2):
        for h0,h1,h2 in product(range(4), repeat=3):
            # Predicted Q_j depends on prior actual raw links, not H only.
            q0 = (u+tag0) % 4
            v0 = (q0+h0)%4
            q1 = (v0+u+tag0)%4
            v1 = (q1+h1)%4
            q2 = (2*v1+v0+tag0)%4
            v2 = (q2+h2)%4
            # later two-valued tag law depends on all outputs, normalized.
            later = F(v2+1, 5)
            for prob in (later, 1-later):
                w = (mic_weight[u]*F(1,2)*weights[0][h0]*
                     weights[1][h1]*weights[2][h2]*prob)
                hh = ((v0-q0)%4,(v1-q1)%4,(v2-q2)%4)
                joint[hh] = joint.get(hh,F(0))+w
                # A predictable choice at stage 1: select if previous v0 odd.
                # Factor is 1 on no selection, event divided by its probability otherwise.
                select = bool(v0 % 2)
                p1 = sum(weights[1][h] for h in target[0])
                step1 = F(1) if not select else F(int(h1 in target[0]),1)/p1
                # stage 2 choice depends on previously revealed v1, unrestricted otherwise.
                step2 = F(1) if not v1%2 else F(int(h2 in target[1]),1)/p2
                adaptive += w*step1*step2
mu = sum(mic_weight)
for h in product(range(4),repeat=3):
    assert joint[h] == mu*weights[0][h[0]]*weights[1][h[1]]*weights[2][h[2]]
assert adaptive == mu
# Negative control: outcome-dependent selection of rare event and then
# multiplying by inverse probability yields expectation >1, not a reserve.
p = weights[0][2]
assert p*(1/p)+(1-p) > 1
print(f'PASS: {n} radial tilt/tail tests, {len(joint)} exact joint innovation cells, adaptive normalized reserve, nonpredictable negative control')
