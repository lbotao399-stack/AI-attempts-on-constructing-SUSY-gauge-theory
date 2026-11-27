#!/usr/bin/env python3
"""Prepare a zero-credit map proposal from the verified complete prior map.

This helper does not accept a proof or grant any new leaf credit. The input
ledger is immutable and every previous scientific record is checked after
the new nesting is removed. Later acceptance requires actual evidence pins.
"""
from __future__ import annotations
import copy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path

STAGE = Path(__file__).resolve().parent
HERE = STAGE / 'work/n1/milestones'
OLD = HERE / 'history/map_1_2_0/ledger.json'
PARENT = '9b4dac37de58729ce0734963ab47e287e1cfee33'
spec = importlib.util.spec_from_file_location('pending_anchor_manager', HERE / 'manage.py')
manager = importlib.util.module_from_spec(spec)
spec.loader.exec_module(manager)


def main():
    raw = OLD.read_bytes()
    assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == '6c82c249e379c9e29f08b926dbdea348078cf593'
    old = json.loads(raw, parse_float=Fraction)
    data = copy.deepcopy(old)
    assert old['map_version'] == '1.2.0' and len(old['evidence']) == 700
    b08 = next(m for m in data['milestones'] if m['id'] == 'B08')
    part = b08['credit_parts'][1]['credit_parts'][1]
    assert part['id'] == 'B08.2.2' and part['routes']['wilson_majorana']['status'] == 'partial'
    part['credit_divisor'] = 50
    part['credit_conjunction'] = (
        'The unchanged B08.2.2 statement is the conjunction of a quantitative absolute '
        'calibration of the original physical prescription on an admitted same-family '
        'domain (B08.2.2.1), and every remaining original conditioning requirement on '
        'the actual domains used for tuning and the trajectory (B08.2.2.2). The latter '
        'must establish the applicability and sufficiency of the physical margin there. '
        'Neither a finite candidate domain nor a very small anchor alone supplies that '
        'remaining statement. A full proof of the unchanged parent supplies both leaves; '
        'an equivalent physical prescription keeps its own sufficient well-posedness theorem. '
        'No prescribed coefficient method, every-coupling claim, global mass strip, power-law '
        'rate, physical spectral gap, exact-root condition or additional continuum milestone '
        'is imposed. Parent credit is the sum of complete leaves, without a second award.'
    )
    anchor = {
        'id': 'B08.2.2.1',
        'title': 'Quantitative absolute calibration of the physical mass prescription',
        'credit_units': 1,
        'acceptance': [
            'Prove a quantitative absolute scale for the nondegeneracy required by the same original physical mass prescription, on a nonempty admitted parameter domain at each required cutoff of one allowed simultaneous coupling family. State its cutoff dependence and retain the original physical normalization and complete source conventions.',
            'For the original Wilson prescription, supply a proved positive lower bound for the modulus of the original normalized Ward determinant at its original separation on the stated domain, after all required independent integrations. A bound only relative to an unknown determinant value, generic nonvanishing, a source-free partition bound or positivity of an auxiliary kernel does not supply this absolute calibration.',
            'A proved equivalent physical mass prescription may supply the corresponding absolute well-posedness scale it actually needs. No particular closed-form expression, coefficient-extraction argument, all-coupling theorem, every-interval theorem, or prescribed decay rate is required. Relating the calibrated domain to actual critical tuning and proving that its losses suffice there remain in B08.2.2.2.'
        ],
        'scope_boundary': 'Only the necessary quantitative absolute physical calibration. This leaf does not locate a critical mass, certify sufficient conditioning on an actual critical domain, or establish a tuning residual, trajectory, renormalized source norm or general-theta construction.',
        'depends_on_parts': ['B08.1', 'B08.2.1'],
        'route_acceptance': {}, 'evidence': [], 'routes': {}
    }
    remaining = {
        'id': 'B08.2.2.2',
        'title': 'Sufficient physical conditioning on the actual tuning and trajectory domains',
        'credit_units': 4,
        'acceptance': [
            'Supply every remaining unchanged B08.2.2 acceptance clause. Establish that the absolute calibration and complete physical response bounds apply on the actual parameter domains used by the original mass-tuning argument and compatible trajectory, with cutoff dependence sufficient for those uses.',
            'Relate these actual domains to the same physical prescription and simultaneous coupling data from B08.2.1. For the Wilson quotient, control the original normalized determinant and every necessary complete coefficient comparison on those domains after all independent integrations. A denominator-selected candidate interval, even with an absolute lower bound, does not establish this relation or sufficiency.',
            'Retain all original parent route restrictions and equivalent-prescription options. No physical spectral gap, arbitrary global strip, compulsory bracket, exact root at every cutoff, fixed-terminal coordinate or extra C14/C15 theorem is added. The critical-root or physical-residual and trajectory conclusions remain assigned to B08.3-B08.5.'
        ],
        'scope_boundary': 'The full remainder of original B08.2.2, including actual-domain applicability and sufficient physical losses. Completion together with B08.2.2.1 must be a proof of every unchanged parent condition.',
        'depends_on_parts': ['B08.1', 'B08.2.1', 'B08.2.2.1'],
        'route_acceptance': copy.deepcopy(part['route_acceptance']),
        'evidence': [], 'routes': {}
    }
    for route in part['routes']:
        if route == 'wilson_majorana':
            anchor['route_acceptance'][route] = [
                'Use the original Wilson normalized determinant, original physical separation and one allowed simultaneous coupling family, with all clovers, spinor/color positions, thermal signs and independent integrated histories retained, or prove a genuinely equivalent physical prescription with its sufficient absolute calibration.',
                'The finite domain must belong to that same physical law. An auxiliary normalized transfer or contact form is not the physical determinant. Critical-domain placement and adequate rates there are not inferred from this leaf.'
            ]
        else:
            anchor['route_acceptance'][route] = [
                'Use this native route\'s own normalized physical prescription and complete source family. Supply its necessary quantitative absolute well-posedness scale on an admitted same-family domain; do not assume the Wilson determinant or import the other native measure without a proved comparison.'
            ]
        for leaf in (anchor, remaining):
            gap = ('A separately accepted quantitative absolute calibration is not yet recorded for this route.'
                   if leaf is anchor else 'Actual-domain applicability and sufficient conditioning for the original tuning and trajectory remain unproved.')
            leaf['routes'][route] = {
                'status': 'partial', 'closure_note': gap, 'closure_evidence': [],
                'hypothesis_checks': [], 'excluded_claims': [], 'remaining_condition': gap,
                'next_action': 'Supply and separately review this exact physical obligation at immutable proof and review pins.'
            }
    part['credit_parts'] = [anchor, remaining]
    data['scoring_revision_history'].append(copy.deepcopy(old['scoring_revision']))
    scores = {'native_original': Fraction(25), 'native_corners': Fraction(26), 'wilson_majorana': Fraction(403, 10)}
    records = {r: manager.rational_record(v) for r, v in scores.items()}
    zero = {r: manager.rational_record(0) for r in scores}
    data['map_version'] = '1.3.0'
    data['scoring_revision'] = {
        'from_map_version': '1.2.0', 'to_map_version': '1.3.0',
        'kind': 'total_preserving_pending_absolute_calibration_refinement',
        'date_utc': '2026-11-27', 'human_operator': 'Li Botao',
        'proposal_author': 'ChatGPT, GPT-6 Astra Pro, /root',
        'user_request': 'continue to work, until reach 40.32',
        'parent_commit': PARENT, 'previous_assessment_commit': PARENT,
        'previous_ledger_blob': '6c82c249e379c9e29f08b926dbdea348078cf593',
        'previous_assessment_blob': '31342505a427260131edb07610cb201881d35b39',
        'previous_assessment_path': 'history/map_1_2_0/assessment.json',
        'original_map_version': '1.0.0', 'original_assessment_path': 'history/map_1_0_0/assessment.json',
        'original_route_scores': copy.deepcopy(old['scoring_revision']['original_route_scores']),
        'old_to_new': {'B08.2.2': ['B08.2.2.1', 'B08.2.2.2']},
        'preserved_original_milestones': 75, 'preserved_original_route_records': 225,
        'preserved_prior_part_records': 7, 'preserved_prior_part_route_records': 21,
        'preserved_prior_evidence_objects': 700, 'atomic_gate_count': 81,
        'category_budgets_unchanged': True,
        'previous_route_scores_rational': copy.deepcopy(records),
        'revised_accounting_baseline_rational': copy.deepcopy(records),
        'no_new_proof_route_scores_rational': copy.deepcopy(records),
        'new_mathematical_score_increment_rational': copy.deepcopy(zero),
        'accounting_only_score_increment_rational': copy.deepcopy(zero),
        'proposed_if_new_theorem_accepted_increment_rational': {
            r: manager.rational_record(Fraction(1, 50) if r == 'wilson_majorana' else 0) for r in scores
        },
        'accounting_change_reason': 'Pending map 1.3.0 preserves the complete B08.2.2 tenth and subdivides it into absolute physical calibration of weight 1/50 and remaining actual-domain conditioning of weight 4/50. The prior assessment and new-map old-evidence baseline both remain exactly Wilson 403/10=40.3. The subdivision adds zero points. Both new leaves remain incomplete until separately accepted new proof and actual immutable review evidence justify completion. The proposed absolute-anchor theorem could earn only the first 1/50; critical-domain placement, sufficient conditioning there, tuning and the trajectory remain open. Both native scores stay unchanged. This is the historical theta-zero route; the general-theta family remains unassessed.',
        'review_status': 'pending', 'review_evidence': [],
        'publication_condition': 'No new credit before the quantitative absolute-anchor proof, distinct analytic and scientific-conjunction reviews, implementation review and actual published output have been verified at immutable pins.'
    }
    restored = copy.deepcopy(data)
    restored['map_version'] = old['map_version']
    restored['scoring_revision'] = old['scoring_revision']
    restored['scoring_revision_history'].pop()
    target = next(m for m in restored['milestones'] if m['id'] == 'B08')['credit_parts'][1]['credit_parts'][1]
    for key in ('credit_parts', 'credit_divisor', 'credit_conjunction'):
        target.pop(key)
    assert restored == old, 'Unexpected prior-record change in pending proposal'
    assert manager.validate(data) == []
    result = manager.assess(data)
    assert result['route_scores'] == scores and result['atomic_gate_count'] == 81
    (HERE / 'ledger.json').write_text(manager.exact_json(data) + '\n')
    for name, text in manager.products(data).items():
        (HERE / name).write_text(text)
    (STAGE / 'pending_refinement_receipt.json').write_text(json.dumps({
        'author': 'ChatGPT, GPT-6 Astra Pro, /root', 'scientific_parent': PARENT,
        'prior_records_recovered_exactly': True, 'evidence_count': len(data['evidence']),
        'review_status': 'pending', 'atomic_gate_count': 81,
        'old_evidence_route_scores_rational': records, 'new_credit': 0
    }, indent=2) + '\n')
    print(manager.exact_json({'pending': True, 'atomic_gates': 81, 'route_scores': result['route_scores']}))


if __name__ == '__main__':
    main()
