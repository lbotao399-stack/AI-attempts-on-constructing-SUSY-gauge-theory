#!/usr/bin/env python3
"""New exact original-torus checks for the FU01 density-range obstruction.

No old finite-box certificate is imported or replayed. No Haar integral is
numerically evaluated. The all-volume proof is in obstruction.md.
"""
from fractions import Fraction as F
from itertools import combinations, product
import json

# Q(sqrt(2)); no floating point or approximate trigonometry.
ZERO = (F(0), F(0))
ONE = (F(1), F(0))
ROOT_HALF = (F(0), F(1, 2))


def s_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def s_neg(a):
    return (-a[0], -a[1])


def s_mul(a, b):
    return (a[0] * b[0] + 2 * a[1] * b[1],
            a[0] * b[1] + a[1] * b[0])


def s_sum(items):
    answer = ZERO
    for item in items:
        answer = s_add(answer, item)
    return answer


def q_mul(a, b):
    # q=(a0,a1,a2,a3) denotes a0 I + i sum_j aj sigma_j.
    # Therefore the vector cross-product has the minus sign.
    return (
        s_add(s_mul(a[0], b[0]),
              s_neg(s_sum(s_mul(a[j], b[j]) for j in range(1, 4)))),
        s_sum([s_mul(a[0], b[1]), s_mul(a[1], b[0]),
               s_neg(s_mul(a[2], b[3])), s_mul(a[3], b[2])]),
        s_sum([s_mul(a[0], b[2]), s_mul(a[2], b[0]),
               s_neg(s_mul(a[3], b[1])), s_mul(a[1], b[3])]),
        s_sum([s_mul(a[0], b[3]), s_mul(a[3], b[0]),
               s_neg(s_mul(a[1], b[2])), s_mul(a[2], b[1])]),
    )


def q_conj(a):
    return (a[0], s_neg(a[1]), s_neg(a[2]), s_neg(a[3]))


def commutator(a, b):
    return q_mul(q_mul(q_mul(a, b), q_conj(a)), q_conj(b))


identity = (ONE, ZERO, ZERO, ZERO)
links = [
    (ZERO, ONE, ZERO, ZERO),
    (ROOT_HALF, ZERO, ROOT_HALF, ZERO),
    (ROOT_HALF, ZERO, ROOT_HALF, ZERO),
    (ROOT_HALF, ZERO, ROOT_HALF, ZERO),
]
for q in links:
    assert q_mul(q, q_conj(q)) == identity
commutator_traces = {}
for mu, nu in combinations(range(4), 2):
    scalar = commutator(links[mu], links[nu])[0]
    expected = ZERO if mu == 0 else ONE
    assert scalar == expected, (mu, nu, scalar)
    commutator_traces[str((mu + 1, nu + 1))] = int(scalar[0])


def shift(x, mu, n):
    y = list(x)
    y[mu] = (y[mu] + 1) % n
    return tuple(y)


def edges(x, mu, nu, n):
    return ((x, mu), (shift(x, mu, n), nu),
            (shift(x, nu, n), mu), (x, nu))


def parity_link(x, mu):
    return sum(x[:mu]) % 2


geometry = []
for n in (3, 4, 6, 8):
    incidence = {}
    negative_faces = 0
    zero_coupling_faces = 0
    for x in product(range(n), repeat=4):
        for mu, nu in combinations(range(4), 2):
            face = edges(x, mu, nu, n)
            assert len(set(face)) == 4
            for edge in face:
                incidence[edge] = incidence.get(edge, 0) + 1
            negative_faces += sum(parity_link(y, axis)
                                  for y, axis in face) % 2
            zero_coupling_faces += (mu == 0)
    assert len(incidence) == 4 * n**4
    assert set(incidence.values()) == {6}
    assert zero_coupling_faces == 3 * n**4
    if n % 2 == 0:
        assert negative_faces == 6 * n**4
    else:
        assert negative_faces < 6 * n**4  # even-period condition is real.
    geometry.append({
        "N": n, "sites": n**4, "bonds": len(incidence),
        "plaquettes": 6 * n**4,
        "zero_coupling_plaquettes": zero_coupling_faces,
        "center_negative_plaquettes": negative_faces,
        "read_degree": 6,
    })


def xor_edges(faces, n):
    odd = set()
    for x, mu, nu in faces:
        odd.symmetric_difference_update(edges(x, mu, nu, n))
    return odd


# These are incidences of actual cells/planes of the original 3^4 torus,
# not a substitute probability law. Check the character cancellation
# mechanism used in the all-subsets expansion of the written proof.
n = 3
origin = (0, 0, 0, 0)
character_checks = 0
for directions in combinations(range(4), 3):
    faces = []
    for mu, nu in combinations(directions, 2):
        other = next(j for j in directions if j not in (mu, nu))
        faces.extend([(origin, mu, nu),
                      (shift(origin, other, n), mu, nu)])
    for mask in range(1 << 6):
        selected = [face for j, face in enumerate(faces)
                    if mask & (1 << j)]
        assert (not xor_edges(selected, n)) == (mask in (0, 63))
        character_checks += 1
for mu, nu in combinations(range(4), 2):
    for fixed in product(range(n), repeat=2):
        remaining = [i for i in range(4) if i not in (mu, nu)]
        faces = []
        for i, j in product(range(n), repeat=2):
            x = [0] * 4
            x[mu], x[nu] = i, j
            x[remaining[0]], x[remaining[1]] = fixed
            faces.append((tuple(x), mu, nu))
        assert not xor_edges(faces, n)
        character_checks += 1

# At beta=4 log N all density factors below are exact rationals/powers.
for n in range(3, 513):
    cosh_beta = F(n**8 + 1, 2 * n**4)
    cosh_six_beta = F(n**48 + 1, 2 * n**24)
    assert cosh_beta >= n**3
    assert F(1) < cosh_six_beta <= n**24
    # Deleted-coupling monotonicity: each newly admitted surface monomial
    # has a nonnegative coefficient and 0<=tanh(beta)<1.
    tangent = F(n**8 - 1, n**8 + 1)
    assert 0 < tangent < 1
    assert cosh_beta * (1 + tangent) == n**4

n = 432
v = n**4
d0 = F(1, 2500000000000000000)  # inherited P05, not rerun here.
accepted_range_threshold = (1 + d0) / (1 - d0)
assert accepted_range_threshold < 3
failed_bound_at_three = d0 - (3 - 1) * (1 - d0) / 2
assert failed_bound_at_three == 2 * d0 - 1 < 0
assert (v, 3 * v, 9 * v, 48 * v) == (
    34828517376, 104485552128, 313456656384, 1671768834048)
print(json.dumps({
    "status": "PASS",
    "arithmetic": "exact Q(sqrt(2)), integer torus incidence, Fraction",
    "commutator_half_traces": commutator_traces,
    "geometry_checks": geometry,
    "original_torus_character_checks": character_checks,
    "rational_beta_factor_checks": 510,
    "N432_new_range_certificate": {
        "V": v,
        "unaveraged_even_period_range":
            {"base": n, "exponent": 48 * v},
        "after_complete_center_conditioning":
            {"base_numerator": n**8 + 1,
             "base_denominator": 2 * n**4,
             "exponent": 3 * v},
        "weaker_integer_lower_bound":
            {"base": n, "exponent": 9 * v},
        "lambda0_required_relative_negative_loss_less_than":
            "1/(432^313456656384-1)",
        "inherited_d0": str(d0),
        "largest_range_ratio_accepted_by_inherited_loss_budget":
            str(accepted_range_threshold),
        "failed_denominator_budget_divided_by_a_at_range3":
            str(failed_bound_at_three),
    },
    "negative_controls": [
        "all-minus-plaquette center dressing fails on odd periods",
        "inherited scalar loss guarantee fails the new actual range threshold",
    ],
    "scope":
        "New group/geometry/range certificates only. No Haar integral, "
        "old finite-box replay, tuned-root identification, physical-TV "
        "growth claim, or assertion that the optimized signed dual fails."
}, indent=2))
