#!/usr/bin/env python3
"""Build an isolated proposal, without editing any canonical file."""
from __future__ import annotations
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / 'susy-live/n1/milestones/ledger.json'


def find(record, identifier):
    if isinstance(record, dict):
        if record.get('id') == identifier:
            return record
        for value in record.values():
            result = find(value, identifier)
            if result is not None:
                return result
    elif isinstance(record, list):
        for value in record:
            result = find(value, identifier)
            if result is not None:
                return result


ledger = json.loads(BASE.read_text())
parent = find(ledger, 'B08.3')
alternative = parent['credit_parts'][0]['acceptance'][-1]
native_old = parent['credit_parts'][0]['route_acceptance']['native_original'][0]
native_new = native_old.replace('other four budget shares', 'other five budget shares')
native_new = native_new.replace('The five shares', 'The six shares')
native_new = native_new.replace('not five independently', 'not six independently')

child = {
    'id': 'B08.3.6',
    'title': 'Uniform actual complete-current normalization and local transport',
    'credit_units': 2,
    'acceptance': [
        'For the original complete two-step current and physical normalization, establish an explicit uniform upper bound for 18+6 log(m+7)+3 log(lambda_0(beta)) + log[sum_a ||(T T_chi_a T) T^((N-t-4)/2)||_2^2/(N^3 Z_N c_2(t))]/[(t-4)N^3]. The upper bound must be an explicitly given function of beta independent of N and m whose quotient by beta tends to zero. Retain the actual complete current in the denominator; a bare-reference scale or an unspecified common amplitude is insufficient.',
        'Prove explicit bounds tending to zero for both the normalized squared kinetic half-conjugation difference (K^(-1/2) U_e K^(1/2)-U_e) applied to the entire original current column in its declared kinetic-centered presentation, and the original spatial plaquette multiplication 1-tr(U_p)/2 in the full potential-centered current norm at the specified cut. Every original spinor row, source term, link representation and Fock occupation must remain. Transform the whole source and transfer by the same polar unitary; do not identify an untransformed composite with a bare multiplier.',
        'The quantitative statement must hold uniformly in |m|<=1/2592 and every 3-divisible N>=36 at t=N/3 for beta>=4, and consequently on every prescribed fixed-positive-K0 logarithmic tail beta_N=4 log N/K0, including K0=1. Finite cutoffs outside this tail remain subject to every unchanged original physical tuning requirement. The same original full gauge/Majorana law and all normalization factors are used. This theorem does not solve a prescribed physical output-coupling constraint.',
        'The actual source normalization, fractional smoothing, physical short-source lower anchor, complete density/coefficient estimates, spatial-volume cancellation and the kinetic/plaquette consequences count together as this single supplier. Previously credited positivity, source faithfulness, finite conditioning, local common-zero geometry and strict electric/magnetic response receive no additional credit.',
        'The local moments concern exactly the stated positive current norms. A complete mixed Ward-error source, an arbitrary ordered inserted event, a numerator sign or an admissible mass may not be inferred without its separate complete proof. All B08.3.3-B08.3.5 actual-sign, common-family, admissibility, output-coupling and physical-residual clauses remain in force.',
        alternative,
    ],
    'scope_boundary': 'One complete shared quantitative supplier for the original current method. It establishes same-current normalization and vanishing local moments on the declared family, but does not establish the entire Ward-source comparison, any actual numerator sign, a common-zero exclusion, admissible tuned masses or the original N-scaled residual limit.',
    'depends_on_parts': ['B08.1', 'B08.2'],
    'route_acceptance': {},
    'routes': {},
}

for route in ('native_original', 'native_corners'):
    child['route_acceptance'][route] = [
        'This Wilson-focused supplier introduces no new native proof obligation or intermediate native completion credit. Completion of the unchanged whole native B08.3 statement discharges all six budget shares together. They partition its former one-fifth budget and are not independently counted copies of a native result.',
        *parent['acceptance'], *parent['route_acceptance'][route],
    ]
    child['routes'][route] = {
        'status': 'open',
        'closure_note': 'No whole original B08.3 proof is supplied for this native route; no intermediate native credit is proposed.',
        'closure_evidence': [], 'hypothesis_checks': [],
        'excluded_claims': ['No transfer of Wilson-specific intermediate credit.'],
        'remaining_condition': 'Prove the unchanged whole native B08.3 statement.',
        'next_action': 'Supply the complete native physical tuning or controlled-residual theorem.',
    }

child['route_acceptance']['wilson_majorana'] = [
    'Apply the full displayed statement to the original normalized Wilson Ward current, complete physical Hilbert space, periodic spatial links and antiperiodic temporal Majorana field, all clover leaves and exact coherent normalization. All products of integrated amplitudes retain their original independent integrations.',
    alternative,
]
child['routes']['wilson_majorana'] = {
    'status': 'open',
    'closure_note': 'Isolated proposal: the final corrected theorem is mathematically accepted and matches this proposed criterion, but separate criterion/budget review, immutable evidence pins, and separately reviewed implementation remain necessary. This file awards no credit.',
    'closure_evidence': [], 'hypothesis_checks': [],
    'excluded_claims': ['No whole Ward-defect comparison, actual numerator sign, admissibility, tuned mass, N-scaled mass limit, output-coupling solution, compatible trajectory, source identification, general-theta score or full interacting N=36 integral.'],
    'remaining_condition': 'Obtain separate review of the proposed criterion and budget, bind final corrected whole-proof acceptance, this scope audit, and the distinct implementation review to actual immutable evidence, then apply the complete criterion.',
    'next_action': 'Review the final actual-current theorem and exact canonical implementation; continue the original physical tuning work.',
}

proposal = {
    'status': 'isolated_pending_proposal_no_canonical_changes',
    'proposed_map_version': '1.5.0',
    'reviewer': 'ChatGPT, GPT-6 Astra Pro, /root/scope_audit_4050',
    'input_commit': 'a539cdbd386742764ec36ba1e963eb8bededdca7',
    'input_tree': 'b35ef6f10718326a06236506beaf14146032525e',
    'input_ledger_sha256': hashlib.sha256(BASE.read_bytes()).hexdigest(),
    'retained_parent_fields': {
        key: copy.deepcopy(parent[key]) for key in
        ('id', 'title', 'credit_units', 'acceptance', 'scope_boundary',
         'depends_on_parts', 'route_acceptance', 'common_witness_rule')
    },
    'existing_weight_changes': [
        {'id': 'B08.3.3', 'old_credit_units': 5, 'new_credit_units': 4},
        {'id': 'B08.3.4', 'old_credit_units': 5, 'new_credit_units': 4},
    ],
    'retained_existing_complete_leaf_weights': {'B08.3.1': 1, 'B08.3.2': 1},
    'retained_admissibility_remainder_units': 8,
    'credit_divisor': 100,
    'new_child': child,
    'mathematical_acceptance': {
        'proof_sha256': '1fec807efe643cbd79644f564f2e6354aa1089f536d3b9082c19aa7e597f38cc',
        'corrected_anchor_sha256': 'be3e8cf6eb276bfb83ce9e00784e1b99f8d5030a6ecb610ab84842a36445f1a4',
        'smoothing_sha256': '5849844826abe50814a943b1603db9078ae5a88cf19fc1e0c36df0aa72b2dc68',
        'review_sha256': '26b50c1935fe663219c6b9284acb8bbc2bfe4b0fe7e3914dbbfdd23f850c2e13',
        'review_receipt_sha256': '8bbe8a7b61a69368be2ba06a9a6a7ff90270c8c0a8db2f6e57778a2dea212f0d',
        'criterion_and_budget_review': 'pending separate review; scope reviewer authored the proposal',
    },
    'administrative_native_share_text_change': {
        'applies_only_to': 'First explanatory sentence in existing B08.3.1-B08.3.5 native route acceptance; preserve all scientific statements and retain old bytes in history.',
        'old': native_old,
        'new': native_new,
    },
    'new_parent_credit_conjunction': 'All six children together must satisfy every unchanged original B08.3 generic, route-specific and scope clause. The original parent acceptance, scope, route acceptance, dependencies and one-fifth budget are retained. B08.3.5 retains the entire actual admissible tuning or controlled-residual remainder and all physical quantifiers. The shared current supplier is counted once and cannot discharge the actual signs or existence. Each child admits discharge by a complete alternative original B08.3 proof, including a controlled-residual construction; no particular current norm or sign route becomes mandatory for such a complete proof. Only complete leaf weights are summed, without extra parent credit.',
    'accounting': {
        'new_units': [1, 1, 4, 4, 8, 2],
        'old_evidence_baseline': '2021/50',
        'accounting_only_increment': '0',
        'candidate_new_mathematical_increment': '1/50',
        'candidate_new_total': '1011/25',
        'candidate_new_total_decimal': '40.44',
        'remaining_to_requested_40_50': '3/50',
        'remaining_actual_B08_3_budget': '4/25',
        'native_original_total': '25', 'native_corners_total': '26',
        'old_atomic_gates': 85, 'new_atomic_gates': 86,
        'stable_milestones': 75, 'grand_total': '100',
    },
    'adoption_requirements': [
        'Retain the already frozen and distinctly accepted corrected whole-chain theorem.',
        'Obtain separate criterion/budget review and retain this scope application to the accepted bytes.',
        'Preserve complete prior map/assessment in history.',
        'Obtain distinct implementation and preservation review.',
        'Use real immutable evidence pins; do not invent prospective citations.',
        'Regenerate exact-rational canonical assessments through managers and pass required checks.',
    ],
}

assert sum(proposal['accounting']['new_units']) == 20
assert Fraction(2021, 50) + Fraction(2, 100) == Fraction(1011, 25)
assert Fraction(81, 2) - Fraction(1011, 25) == Fraction(3, 50)
assert child['acceptance'][-1] == alternative
assert child['routes']['wilson_majorana']['status'] == 'open'
assert all(find(ledger, key)['credit_units'] == 1 for key in ('B08.3.1', 'B08.3.2'))
output = HERE / 'proposed_current_supplier_refinement.json'
output.write_text(json.dumps(proposal, indent=2) + '\n')
print(json.dumps({'proposal': str(output), 'canonical_files_changed': False,
                  'pending_new_child': child['id'], 'unit_sum': 20,
                  'primary_scientific_checks_added': 0}, indent=2))
