#!/usr/bin/env python3
"""Exact finite controls for actual normalized October gauge responses.

All arithmetic is rational.  SU(2) matrices are represented by their exact
quaternion coefficients in I,i*sigma_1,i*sigma_2,i*sigma_3.  Ordinary squarefree
parameter jets retain ordered matrix products.  The finite tagged mixture is
an algebraic control of the literal noise formula, not a Haar quadrature or
a proof of physical mixing.  A complete 24-generator polynomial includes all
twelve retained and twelve original odd-source coordinates.
"""

import argparse
from fractions import Fraction as F
from functools import lru_cache
import hashlib
from itertools import combinations
import json
from math import comb, factorial
from pathlib import Path


ONE_Q = (F(1), F(0), F(0), F(0))
ZERO_Q = (F(0),)*4


def quaternion(a=0, b=0, c=0, d=0):
    return tuple(F(x) for x in (a, b, c, d))


def qscale(s, a):
    return tuple(s*x for x in a)


def qmultiply(a, b):
    # (i sigma_j)(i sigma_k) = -delta_jk I - epsilon_jkl i sigma_l.
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (a0*b0-a1*b1-a2*b2-a3*b3,
            a0*b1+b0*a1-a2*b3+a3*b2,
            a0*b2+b0*a2-a3*b1+a1*b3,
            a0*b3+b0*a3-a1*b2+a2*b1)


def qinverse_unit(a):
    result = (a[0], -a[1], -a[2], -a[3])
    assert qmultiply(a, result) == ONE_Q
    return result


GENERATORS = tuple(quaternion(0, *(int(j == k) for j in range(3)))
                   for k in range(3))
for g in GENERATORS:
    assert qmultiply(g, g) == qscale(-1, ONE_Q)


def clean(poly):
    return {m: c for m, c in poly.items() if c}


def add_poly(a, b):
    result = dict(a)
    for m, c in b.items():
        result[m] = result.get(m, F(0))+c
    return clean(result)


def scale_poly(s, p):
    return clean({m: s*c for m, c in p.items()})


def multiply_poly(a, b, exterior=False):
    result = {}
    for i, x in a.items():
        for j, y in b.items():
            if i & j:
                continue
            sign = 1
            if exterior:
                crossings = sum((j & ((1 << k)-1)).bit_count()
                                for k in range(i.bit_length()) if i & (1 << k))
                sign = -1 if crossings % 2 else 1
            m = i | j
            result[m] = result.get(m, F(0))+sign*x*y
    return clean(result)


def exp_jet(p, order):
    assert p.get(0, F(0)) == 0
    out, term = {0: F(1)}, {0: F(1)}
    for k in range(1, order+1):
        term = scale_poly(F(1, k), multiply_poly(term, p))
        out = add_poly(out, term)
    return out


def inverse_jet(p, order):
    assert p[0] == 1
    remainder = add_poly(p, {0: F(-1)})
    out, term = {0: F(1)}, {0: F(1)}
    for _ in range(1, order+1):
        term = multiply_poly(term, scale_poly(-1, remainder))
        out = add_poly(out, term)
    assert multiply_poly(p, out) == {0: F(1)}
    return out


@lru_cache(None)
def partitions(items):
    if not items:
        return ((),)
    first, tail = items[0], items[1:]
    answer = []
    for partition in partitions(tail):
        answer.append(((first,),)+partition)
        for i in range(len(partition)):
            answer.append(partition[:i]+((first,)+partition[i],)+partition[i+1:])
    return tuple(answer)


def make_source_polynomial(state):
    # Full retained spin/color fiber chi_0,...,chi_11 and full original
    # source fiber eta_0,...,eta_11.  No spin/color coordinate is selected out.
    p = {0: F(1)}
    for i in range(12):
        coefficient = F(i+1+2*state, 13+state)
        pair = (1 << i) | (1 << (12+i))
        p = multiply_poly(p, {0: F(1), pair: coefficient}, exterior=True)
    p = multiply_poly(p, {0: F(1), 3: F(1, 5)}, exterior=True)
    p = multiply_poly(p, {0: F(1), 3 << 12: F(-1, 7)}, exterior=True)
    p = multiply_poly(p, {0: F(1), sum(1 << i for i in (4, 5, 6, 7)): F(1, 11)},
                      exterior=True)
    assert p[0] == 1
    assert all(m.bit_count() % 2 == 0 for m in p)
    assert p.get((1 << 24)-1, F(0)) != 0
    for i in range(24):
        assert any(m & (1 << i) for m in p)
    return p


BODY = (F(1), F(17, 16), F(17, 16)**12)
LIKELIHOOD = ((F(1, 3), F(2, 3)), (F(2, 5), F(3, 5)),
              (F(3, 7), F(4, 7)))
ATOMS = tuple((u, t) for u in range(3) for t in range(2))
POSTERIOR = tuple(BODY[u]*LIKELIHOOD[u][t]/sum(BODY) for u, t in ATOMS)
assert sum(POSTERIOR) == 1 and all(p > 0 for p in POSTERIOR)
for row in LIKELIHOOD:
    assert sum(row) == 1
COMMON_BODY_FACTOR = F(17, 16)**120
assert POSTERIOR == tuple(COMMON_BODY_FACTOR*BODY[u]*LIKELIHOOD[u][t]
                          /sum(COMMON_BODY_FACTOR*x for x in BODY) for u, t in ATOMS)


def predictions(atom):
    u, t = atom
    return (qscale(-1 if u == 2 and t == 1 else 1, GENERATORS[(u+t) % 3]),
            qscale(-1 if t == 1 else 1, GENERATORS[(2*u+t+1) % 3]))


def direction(axis, coefficient=F(1), edge=0):
    answer = [ZERO_Q, ZERO_Q]
    answer[edge] = qscale(coefficient, GENERATORS[axis])
    return tuple(answer)


def add_directions(a, b):
    return tuple(tuple(x+y for x, y in zip(ae, be)) for ae, be in zip(a, b))


def direction_sum_norm(a):
    # Every fixture component is a rational multiple of one normalized color.
    answer = F(0)
    for q in a:
        assert q[0] == 0
        nonzero = [abs(x) for x in q[1:] if x]
        assert len(nonzero) <= 1
        answer += sum(nonzero, F(0))
    return answer


def score_jets(word, beta_penalty):
    result = []
    for atom in ATOMS:
        prediction = predictions(atom)
        assert all(p[0] == 0 for p in prediction)
        inverses = tuple(qinverse_unit(p) for p in prediction)
        scores = {}
        for mask in range(1, 1 << len(word)):
            coefficient = F(0)
            for edge in range(2):
                matrix = ONE_Q
                for i in reversed(range(len(word))):
                    if mask & (1 << i):
                        matrix = qmultiply(matrix, word[i][edge])
                coefficient += beta_penalty*qmultiply(matrix, inverses[edge])[0]
            scores[mask] = coefficient
            price = beta_penalty
            for i, a in enumerate(word):
                if mask & (1 << i):
                    price *= direction_sum_norm(a)
            assert abs(coefficient) <= price
        result.append(clean(scores))
    return result


def cumulant_indicator(target, blocks, scores):
    # Arguments are indicator(target), followed by the listed score blocks.
    value = F(0)
    for partition in partitions(tuple(range(len(blocks)+1))):
        product_of_moments = F(1)
        for indices in partition:
            moment = F(0)
            for atom, probability in enumerate(POSTERIOR):
                if 0 in indices and atom != target:
                    continue
                term = probability
                for index in indices:
                    if index:
                        term *= scores[atom].get(blocks[index-1], F(0))
                moment += term
            product_of_moments *= moment
        value += (-1)**(len(partition)-1)*factorial(len(partition)-1)*product_of_moments
    return value


def exact_cumulant_response(word, scores):
    result = [F(0)]*len(ATOMS)
    for partition in partitions(tuple(range(len(word)))):
        blocks = tuple(sum(1 << i for i in indices) for indices in partition)
        for atom in range(len(ATOMS)):
            result[atom] += cumulant_indicator(atom, blocks, scores)
    return result


def complete_polynomial_response(exponentials, denominator_inverse, order, sources):
    # Directly form all source-valued numerator jets, then divide by the
    # source-independent scalar normalizer before reading the full jet.
    numerator = []
    for mask in range(1 << order):
        polynomial = {}
        for atom, probability in enumerate(POSTERIOR):
            polynomial = add_poly(polynomial, scale_poly(
                probability*exponentials[atom].get(mask, F(0)), sources[ATOMS[atom][0]]))
        numerator.append(polynomial)
    top = (1 << order)-1
    response = {}
    for mask in range(1 << order):
        response = add_poly(response, scale_poly(
            denominator_inverse.get(top ^ mask, F(0)), numerator[mask]))
    return response


def touchard(n, parameter):
    return sum((parameter**len(p) for p in partitions(tuple(range(n)))), F(0))


def rational_jet_majorant(order, parameter):
    # Consequence of differentiating N=Z*E and the positive Bell majorant
    # |D^n exp(H)|/exp(H) <= Touchard_n(parameter)*prod(direction norms).
    result = [F(1)]
    for n in range(1, order+1):
        result.append(touchard(n, parameter)+sum(
            (comb(n,k)*touchard(k,parameter)*result[n-k] for k in range(1,n+1)), F(0)))
    return result[-1]


def run_response_case(name, word, beta_penalty, sources, full_source_check):
    order = len(word)
    top = (1 << order)-1
    scores = score_jets(word, beta_penalty)
    exponentials = [exp_jet(s, order) for s in scores]
    denominator = {}
    for probability, exponential in zip(POSTERIOR, exponentials):
        denominator = add_poly(denominator, scale_poly(probability, exponential))
    assert denominator[0] == 1
    denominator_inverse = inverse_jet(denominator, order)
    atomic_responses = [multiply_poly(scale_poly(p,e), denominator_inverse).get(top,F(0))
                        for p,e in zip(POSTERIOR, exponentials)]
    cumulant_responses = exact_cumulant_response(word, scores)
    assert atomic_responses == cumulant_responses
    assert sum(atomic_responses) == 0
    direction_price = F(1)
    for a in word:
        direction_price *= direction_sum_norm(a)
    assert sum(abs(x) for x in atomic_responses) <= rational_jet_majorant(
        order,beta_penalty)*direction_price
    if order == 1:
        assert sum(abs(x) for x in atomic_responses) <= beta_penalty*direction_price
    record = {
        "name": name, "order": order, "beta_times_penalty": str(beta_penalty),
        "all_six_atomic_normalized_responses": [str(x) for x in atomic_responses],
        "ordered_cumulant_identity": True, "normalized_constant_response_zero": True,
        "rational_total_variation_jet_bound": str(rational_jet_majorant(order,beta_penalty)*direction_price),
    }
    if full_source_check:
        actual = complete_polynomial_response(exponentials, denominator_inverse,
                                              order, sources)
        expected = {}
        for atom, coefficient in enumerate(cumulant_responses):
            expected = add_poly(expected, scale_poly(coefficient, sources[ATOMS[atom][0]]))
        assert actual == expected
        assert actual.get(0,F(0)) == 0
        assert actual.get((1<<24)-1,F(0)) != 0
        record.update({
            "all_complete_source_coefficients_equal": True,
            "nonzero_source_response_coefficients": len(actual),
            "saturated_24_generator_coefficient": str(actual[(1<<24)-1]),
            "complete_coefficient_norm_at_h_rho_one": str(sum(abs(x) for x in actual.values())),
        })
    if order == 1:
        unnormalized_body = denominator.get(top,F(0))
        if unnormalized_body:
            record["missing_denominator_negative_control"] = {
                "wrong_body_derivative": str(unnormalized_body),
                "correct_body_derivative": "0",
            }
    return record, atomic_responses


def local_change_checks():
    # Exact likelihood-ratio lemma behind (22): r lies in [1/s,s].
    # At E r=1, its maximal L1 normalized-density difference is
    # 2(s-1)/(s+1).  This is 2*tanh(log(s)/2), without floating arithmetic.
    records = []
    for s in (F(3,2), F(2), F(5)):
        low, high = 1/s, s
        p_high = (1-low)/(high-low)
        p_low = 1-p_high
        normalizer = p_low*low+p_high*high
        assert normalizer == 1
        distance = p_low*abs(low-1)+p_high*abs(high-1)
        assert distance == 2*(s-1)/(s+1)
        for p in (F(1,7),F(2,5),F(3,4),p_high):
            z = (1-p)*low+p*high
            normalized_distance = (1-p)*abs(low/z-1)+p*abs(high/z-1)
            assert normalized_distance <= 2*(s-1)/(s+1)
            assert F(1)/(s*s) <= low/z <= s*s
            assert F(1)/(s*s) <= high/z <= s*s
        records.append({"raw_ratio_lower":str(low),"raw_ratio_upper":str(high),
                        "maximizing_normalizer":"1", "exact_maximum_L1":str(distance)})
    return records


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    sources = [make_source_polynomial(u) for u in range(3)]
    a, b, c = direction(0), direction(1), direction(2,F(2))
    beta_penalty = F(3,2)
    specifications = [("one_bond_first",(a,),True),
                      ("ordered_12",(a,b),True),
                      ("ordered_21",(b,a),False),
                      ("negative_Lie_bracket",(c,),False)]
    for order in (3,4,5):
        specifications.append(("repeated_direction_"+str(order),(a,)*order,False))
    mixed = (
        add_directions(direction(0),direction(1,F(1,2),1)),
        add_directions(direction(1,F(1,3)),direction(2,F(1),1)),
        add_directions(direction(2),direction(0,F(1,5),1)),
        add_directions(direction(0,F(1,2)),direction(1,F(-1,3),1)),
    )
    specifications.append(("two_bond_noncommuting_fourth",mixed,True))
    records, responses = [], {}
    for name,word,full in specifications:
        record, response = run_response_case(name,word,beta_penalty,sources,full)
        records.append(record)
        responses[name] = response
    assert [x-y for x,y in zip(responses["ordered_12"],responses["ordered_21"])] == responses["negative_Lie_bracket"]
    assert responses["ordered_12"] != responses["ordered_21"]
    assert any("missing_denominator_negative_control" in r for r in records)
    proof = Path(__file__).with_name("normalized_conditional_gauge_derivatives.md")
    result = {
        "schema":1,"status":"PASS", "human_operator":"Li Botao",
        "author":"ChatGPT, GPT-6 Astra Pro, body_soul agent",
        "task":"Issue119 actual conditional-measure continuation",
        "input_main":"8a3955f7e378c1e7779e4e9123f4a83a8ce63e84",
        "october_source":"3456e5e75cf8d4cd558955a5c7638fba2d68f464",
        "arithmetic":"Python Fraction; exact SU(2) quaternion products and Grassmann signs",
        "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "proof_sha256":hashlib.sha256(proof.read_bytes()).hexdigest(),
        "finite_law":{
            "fine_states":3,"branch_tags_per_state":2,"coarse_noise_bonds":2,
            "incoming_modified_body_weights":[str(x) for x in BODY],
            "normalized_joint_probabilities":[str(x) for x in POSTERIOR],
            "common_extensive_body_factor_cancels_exactly":True,
            "all_prediction_matrices_in_SU2":True,
            "base_noise_common_to_all_atoms":True,
            "scope":"Finite positive tagged mixture using the actual noise formula; not a Haar quadrature or full physical branch enumeration",
        },
        "complete_source_family":{
            "retained_Majorana_coordinates":12,"original_odd_source_coordinates":12,
            "total_exterior_generators":24,
            "nonzero_coefficients_per_input":[len(p) for p in sources],
            "body":"1", "retained_bilinear_original_contact_and_quartic_terms":True,
            "saturated_coefficient_retained":True,
        },
        "ordered_responses":records,
        "noncommuting_order_control":"D_A D_B - D_B D_A = -D_[A,B], checked on every atomic response",
        "local_change_extremizers":local_change_checks(),
        "excluded_claims":["physical spatial mixing", "global October dirBound budget",
                           "actual full frame/prediction enumeration", "all-scale next-input closure",
                           "new milestone score", "Lean verification"],
    }
    if args.output:
        args.output.parent.mkdir(parents=True,exist_ok=True)
        args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(json.dumps({"status":"PASS","ordered_response_cases":len(records),
                      "complete_24_generator_cases":sum("all_complete_source_coefficients_equal" in r for r in records),
                      "normalized_atoms_per_case":6,"maximum_order":max(r['order'] for r in records),
                      "noncommuting_order_control":True,"missing_denominator_control":True},sort_keys=True))


if __name__ == "__main__":
    main()
