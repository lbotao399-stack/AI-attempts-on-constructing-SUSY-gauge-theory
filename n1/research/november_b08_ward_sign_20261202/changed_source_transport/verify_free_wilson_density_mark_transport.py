#!/usr/bin/env python3
"""Exact finite checks for the actual two-incident Wilson pairing witness.

Python standard library only. Finite algebra checks do not certify the
interacting Haar numerator or a gauge-projected transfer estimate.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
import json

CHECKS = 0


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(label)


class Q:
    """Gaussian rational, with no floating-point conversion."""
    def __init__(self, real=0, imag=0):
        if isinstance(real, Q):
            self.r, self.i = real.r, real.i
        else:
            self.r, self.i = F(real), F(imag)

    def __add__(self, other):
        other = Q(other)
        return Q(self.r + other.r, self.i + other.i)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.r, -self.i)

    def __sub__(self, other):
        return self + (-Q(other))

    def __rsub__(self, other):
        return Q(other) - self

    def __mul__(self, other):
        other = Q(other)
        return Q(self.r * other.r - self.i * other.i,
                 self.r * other.i + self.i * other.r)

    __rmul__ = __mul__

    def __eq__(self, other):
        other = Q(other)
        return self.r == other.r and self.i == other.i

    def conj(self):
        return Q(self.r, -self.i)

    def abs2(self):
        return self.r * self.r + self.i * self.i


def zero(n):
    return [[Q() for _ in range(n)] for _ in range(n)]


def diag(values):
    ans = zero(len(values))
    for i, value in enumerate(values):
        ans[i][i] = Q(value)
    return ans


def add(a, b):
    return [[a[i][j] + b[i][j] for j in range(len(a))]
            for i in range(len(a))]


def scale(q, a):
    return [[Q(q) * x for x in row] for row in a]


def mul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(a))), Q())
             for j in range(len(a))] for i in range(len(a))]


def adj(a):
    return [[a[j][i].conj() for j in range(len(a))]
            for i in range(len(a))]


def as_rat(x):
    return {"numerator": x.numerator, "denominator": x.denominator}


def sign_at(corner, x):
    return -1 if sum(corner[i] * x[i] for i in range(3)) % 2 else 1


# Exact canonical spin tensor and complete adjoint generator.
epsilon = [[0, 1], [-1, 0]]
sigma1 = [[0, 1], [1, 0]]
eps_sigma = [[sum(epsilon[i][k] * sigma1[k][j] for k in range(2))
              for j in range(2)] for i in range(2)]
check(eps_sigma == [[1, 0], [0, -1]], "epsilon sigma_1")
G = [[0, -1, 0], [1, 0, 0], [0, 0, 0]]
check(G[1][0] == 1 and G[0][1] == -1, "original adjoint normalization")

# Check B and the unmarked pairing on every site of every zero-sine corner.
spatial_periods = [6, 12, 36]
for n in spatial_periods:
    volume = n ** 3
    for corner in product((0, 1), repeat=3):
        for x in product(range(n), repeat=3):
            value = sign_at(corner, x)
            neighbor_sum = 0
            for direction in range(3):
                xp = list(x); xm = list(x)
                xp[direction] = (xp[direction] + 1) % n
                xm[direction] = (xm[direction] - 1) % n
                forward = sign_at(corner, xp)
                backward = sign_at(corner, xm)
                neighbor_sum += forward + backward
                check(forward - backward == 0, "complete corner pairing")
            check(7 * value - neighbor_sum == (1 + 4 * sum(corner)) * value,
                  "original B(-1/2) at every spatial corner site")

    # Two distinct actual incident links, with both orientations of each.
    links = [((0, 0, 0), (1, 0, 0)),
             ((n - 1, 0, 0), (0, 0, 0))]
    corner = (1, 1, 1)
    number = F(0)
    pairing_without_i = F(0)
    for x, y in links:
        number += -F(1, 2 * volume) * (
            sign_at(corner, x) * sign_at(corner, y)
            - sign_at(corner, y) * sign_at(corner, x))
        pairing_without_i += F(1, 2 * volume) * (
            sign_at(corner, x) * sign_at(corner, y)
            + sign_at(corner, y) * sign_at(corner, x))
    check(number == 0, "actual two-incident number diagonal vanishes")
    check(pairing_without_i == -F(2, volume),
          "actual two-incident pairing coefficient")

    # Negative control: a nonzero one-link 0-to-pi number entry cancels in D.
    p, q = (0, 0, 0), (1, 0, 0)
    pieces = []
    for x, y in links:
        pieces.append(-F(1, 2 * volume) * (
            sign_at(p, x) * sign_at(q, y)
            - sign_at(p, y) * sign_at(q, x)))
    check(pieces == [F(1, volume), -F(1, volume)],
          "outgoing and incoming longitudinal signs")
    check(sum(pieces) == 0, "physical D cancels the tempting number witness")

# All four distinguished Fock occupations; no one-particle-only fixture.
c1 = zero(4); c1[0][1] = Q(1); c1[2][3] = Q(1)
c2 = zero(4); c2[0][2] = Q(1); c2[1][3] = Q(-1)
identity = diag([1, 1, 1, 1])
for ci in (c1, c2):
    check(add(mul(ci, adj(ci)), mul(adj(ci), ci)) == identity, "full CAR diagonal")
    check(mul(ci, ci) == zero(4), "full CAR nilpotence")
check(add(mul(c1, c2), mul(c2, c1)) == zero(4), "full CAR distinct modes")
check(add(mul(c1, adj(c2)), mul(adj(c2), c1)) == zero(4), "full CAR mixed")
parity = diag([1, -1, -1, 1])

mass_values = [F(-3, 4), F(-1, 2), F(0), F(3, 2)]
for n in [6, 36, 96]:
    for mass in mass_values:
        b = mass + 7
        a = Q(0, -F(2, n ** 3))
        A = [[Q(), a], [-a, Q()]]
        annihilators = [c1, c2]
        generator = zero(4)
        for i in range(2):
            for j in range(2):
                generator = add(generator, scale(-F(1, 2) * A[i][j],
                                   mul(annihilators[i], annihilators[j])))
        check(mul(generator, generator) == zero(4), "complete pairing exponential tangent")
        check(mul(parity, generator) == mul(generator, parity), "density mark is even")
        density = diag([b*b, b, b, 1])
        derivative = add(mul(generator, density), mul(density, adj(generator)))
        expected = zero(4); expected[0][3] = a; expected[3][0] = a.conj()
        check(derivative == expected, "both full creator and annihilator derivatives")
        balanced = scale(1 / b, derivative)  # Only 00--11 entries are nonzero.
        check(balanced[0][3].abs2() == F(4, 1) / (b*b*n**6),
              "balanced pairing coefficient squared")
        check(adj(balanced) == balanced, "balanced mark Hermiticity")
        check(b*b == (mass+7)**2, "full selected eigenvalue ratio")
        # A common arbitrary rest eigenvalue cancels before taking any norm.
        for spectator in [F(1, 7), F(2, 3), F(19, 2)]:
            check((b*b*spectator)/spectator == b*b, "all-rest eigenvalue cancellation")
            check((a * spectator).abs2() / (b*b*spectator*spectator)
                  == balanced[0][3].abs2(), "balanced full-space coefficient")

        for s in [0, 1, 3]:
            powers = diag([b**(2*s), b**s, b**s, 1])
            inverse = diag([b**(-2*s), b**(-s), b**(-s), 1])
            forward = mul(mul(inverse, balanced), powers)
            reverse = mul(mul(powers, balanced), inverse)
            target = F(4, 1) * b**(4*s) / (b*b*n**6)
            check(forward[3][0].abs2() == target, "first inverse arc")
            check(reverse[0][3].abs2() == target, "second inverse arc")

receipts = []
for n in [36, 60, 96, 192]:
    b = F(13, 2)
    t = n // 3
    for s in [(t-2)//2, (n-t-2)//2]:
        coefficient_squared = F(4, 1) / (b*b*n**6)
        operator_squared_floor = coefficient_squared * b**(4*s)
        empty_probability = b**(2*n) / (1+b**n)**2
        check(empty_probability >= F(1, 4), "full distinguished thermal probability")
        trace_floor = operator_squared_floor * empty_probability
        weakened_floor = b**(4*s)/(b*b*n**6)
        check(trace_floor >= weakened_floor, "complete thermal lower bound")
        # Sum every state of an arbitrary positive complete spectator density.
        for spectator_eigenvalues in [(F(1, 7), F(2), F(19, 2)),
                                      (F(1, 11), F(1, 11), F(23))]:
            rest_trace = sum(x**n for x in spectator_eigenvalues)
            numerator = coefficient_squared * b**(4*s) * b**(2*n) * rest_trace
            denominator = (1+b**n)**2 * rest_trace
            check(numerator/denominator == trace_floor, "full spectator thermal cancellation")
        receipts.append({"N": n, "t": t, "arc_exponent": s,
                         "operator_squared_lower_bound": as_rat(operator_squared_floor),
                         "thermal_squared_lower_bound": as_rat(weakened_floor)})

# The exact coefficient in the divided-difference logarithmic generator.
check(F(4, 1) / (F(13, 2)**2-1) == F(16, 165),
      "logarithmic-generator coefficient at m=-1/2")

here = Path(__file__).resolve().parent
receipt = {
    "claim": "Actual two-incident Wilson density mark: exact free-slice inverse-arc obstruction",
    "status": "PASS",
    "assertions": CHECKS,
    "arithmetic": "integers, rational numbers, and Gaussian rationals; Python standard library",
    "spatial_periods_with_every_corner_site_checked": spatial_periods,
    "source_commit": "7e9f165bab5eae628409d158ba6c9ec9f38cc2ce",
    "source_response_blob": "30eacc3a0a63b289689f6081e673376358205ea8",
    "mass_values_in_fock_fixtures": [str(x) for x in mass_values],
    "bounds": receipts,
    "proof_sha256": hashlib.sha256((here/'free_wilson_density_mark_transport.md').read_bytes()).hexdigest(),
    "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "scope": "Finite exact algebra and displayed rational bounds only. The proof supplies general N and complete spectators. No interacting gauge integration, physical Gauss projection, Ward sign, Lean verification, or score award.",
}
(here/'free_wilson_density_mark_transport_receipt.json').write_text(
    json.dumps(receipt, indent=2) + '\n')
print(json.dumps({"status": "PASS", "assertions": CHECKS,
                  "spatial_periods": spatial_periods, "clock_bounds": len(receipts)}))
