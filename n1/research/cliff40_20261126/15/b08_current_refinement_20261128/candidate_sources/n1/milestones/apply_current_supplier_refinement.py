#!/usr/bin/env python3
"""Apply the reviewed map1.5 supplier using actual published evidence pins.

This offline application verifies a supplied complete publication-tree receipt
and exact local artifact bytes. It neither publishes Git objects nor invents
commit IDs. The coordinator must obtain the receipt from the actual repository.
The ledger and coordination phases are separate because a newly generated
assessment cannot already exist in the earlier science commit.
"""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
INPUT_COMMIT = 'a539cdbd386742764ec36ba1e963eb8bededdca7'
INPUT_LEDGER_SHA256 = '8feca2eab013148d6b22f8c331ddc541571ff76b660a23d1c5339564cbfde07d'
REPOSITORY = 'lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory'
ROUTES = ('native_original', 'native_corners', 'wilson_majorana')
SPEC = importlib.util.spec_from_file_location('current_supplier_manager', HERE/'manage.py')
manager = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(manager)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(Path(path).read_text(), parse_float=Fraction)


def blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def pinned_commit(value):
    require(isinstance(value, str) and re.fullmatch(r'[0-9a-f]{40}', value),
            'A full actual lowercase publication commit is required.')
    require(len(set(value)) > 1, 'A repeated-character placeholder is not a publication pin.')
    return value


def exact_routes(wilson=0, native_original=0, native_corners=0):
    return {route: manager.rational_record(value) for route,value in
            zip(ROUTES, (native_original,native_corners,wilson))}


def tuning(ledger):
    return next(part for milestone in ledger['milestones'] if milestone['id']=='B08'
                for part in milestone['credit_parts'] if part['id']=='B08.3')


def baseline_atoms(ledger):
    return sorted(route+':'+atom['id'] for milestone in ledger['milestones']
                  for atom,_ in manager.atomic_entries(milestone)
                  for route in ROUTES if atom['routes'][route]['status']=='complete')


def prepare_candidate(old, proposal, old_ledger_bytes, old_assessment_bytes):
    """Pure preparation: new supplier remains open, no prospective evidence."""
    require(hashlib.sha256(old_ledger_bytes).hexdigest()==INPUT_LEDGER_SHA256,
            'The frozen complete map1.4 input ledger differs.')
    require(old['map_version']=='1.4.0' and proposal['proposed_map_version']=='1.5.0',
            'Expected the frozen map1.4 input and separately reviewed map1.5 proposal.')
    require(proposal['input_commit']==INPUT_COMMIT
            and proposal['input_ledger_sha256']==INPUT_LEDGER_SHA256,
            'Criterion proposal does not bind the same original input.')
    result=copy.deepcopy(old)
    parent=tuning(result)
    for key,value in proposal['retained_parent_fields'].items():
        require(parent[key]==value, 'Retained original B08.3 field differs: '+key)
    require([child['id'] for child in parent['credit_parts']]
            ==['B08.3.1','B08.3.2','B08.3.3','B08.3.4','B08.3.5'],
            'The frozen original five-child order differs.')
    for change in proposal['existing_weight_changes']:
        child=next(c for c in parent['credit_parts'] if c['id']==change['id'])
        require(child['credit_units']==change['old_credit_units'], 'Old open-sign weight differs.')
        child['credit_units']=change['new_credit_units']
    administrative=proposal['administrative_native_share_text_change']
    for child in parent['credit_parts']:
        for route in ('native_original','native_corners'):
            require(child['route_acceptance'][route][0]==administrative['old'],
                    'The preserved native explanatory sentence differs.')
            child['route_acceptance'][route][0]=administrative['new']
    parent['credit_parts'].append(copy.deepcopy(proposal['new_child']))
    parent['credit_conjunction']=proposal['new_parent_credit_conjunction']
    require(parent['credit_divisor']==100
            and [c['credit_units'] for c in parent['credit_parts']]==[1,1,4,4,8,2],
            'The approved absolute hundredth-point weights differ.')
    require(sum(Fraction(c['credit_units'],100) for c in parent['credit_parts'])==Fraction(1,5),
            'The original one-fifth parent budget must be preserved.')
    old_result=manager.assess(old)
    require(old_result['route_scores']=={'native_original':25,'native_corners':26,
                                        'wilson_majorana':Fraction(2021,50)},
            'The frozen original baseline score differs.')
    result['map_version']='1.5.0'
    result['assessment_date']='2026-11-28'
    result['scoring_revision_history'].append(copy.deepcopy(old['scoring_revision']))
    original=old['scoring_revision']
    result['scoring_revision']={
        'from_map_version':'1.4.0','to_map_version':'1.5.0',
        'kind':'total_preserving_shared_current_supplier_with_new_mathematical_proof',
        'date_utc':'2026-11-28','human_operator':'Li Botao',
        'proposal_author':'ChatGPT, GPT-6 Astra Pro, /root/scope_audit_4050',
        'implementation_author':'ChatGPT, GPT-6 Astra Pro, /root/actual_admissibility_4050',
        'user_request':'continue to contribute until reach 40.50',
        'parent_commit':INPUT_COMMIT,'previous_assessment_commit':INPUT_COMMIT,
        'previous_ledger_blob':blob(old_ledger_bytes),
        'previous_assessment_blob':blob(old_assessment_bytes),
        'previous_assessment_path':'history/map_1_4_0/assessment.json',
        'original_map_version':original['original_map_version'],
        'original_assessment_path':original['original_assessment_path'],
        'original_route_scores':copy.deepcopy(original['original_route_scores']),
        'old_to_new':{'B08.3':[child['id'] for child in parent['credit_parts']]},
        'preserved_original_milestones':75,'preserved_original_route_records':225,
        'preserved_prior_evidence_objects':len(old['evidence']),
        'preserved_prior_assessment_updates':len(old['assessment_updates']),
        'atomic_gate_count':86,'category_budgets_unchanged':True,
        'previous_route_scores_rational':copy.deepcopy(old_result['route_scores_rational']),
        'revised_accounting_baseline_rational':copy.deepcopy(old_result['route_scores_rational']),
        'no_new_proof_route_scores_rational':copy.deepcopy(old_result['route_scores_rational']),
        'new_mathematical_score_increment_rational':exact_routes(),
        'accounting_only_score_increment_rational':exact_routes(),
        'baseline_completed_route_atoms':baseline_atoms(old),
        'review_status':'pending','review_evidence':[],
        'accounting_change_reason':
            'Map1.5.0 preserves the complete original B08.3 one-fifth acceptance, all prior credit and '
            'the full 8/100 admissibility or controlled-residual remainder. One hundredth from each '
            'unfinished sign budget funds the single 2/100 complete-current normalization and local-transport '
            'supplier. The old-evidence baseline remains2021/50=40.42 and the accounting increment is zero. '
            'This isolated preparation has no newly completed supplier and no new mathematical increment. '
            'Only a separately reviewed new proof with actual immutable pins can give1011/25=40.44. '
            'Native25/26 remain; actual signs, tuning and the requested40.50 remain unproved.',
        'publication_condition':
            'Publish only after separate scientific, criterion and actual-output implementation review; '
            'the coordination copy must bind a real later commit containing the exact generated assessment.'}
    require(manager.validate(result)==[], 'Prepared candidate failed canonical validation: '
            +'; '.join(manager.validate(result)))
    return result


def verify_publication_binding(path):
    """Read an actual GitHub complete-tree receipt and verify every local blob.

    Required JSON: repository, commit, tree:{sha,truncated:false,tree:[GitHub
    tree entries]}, files:[{role,path,local_path,sha256,kind,scope,sections?}].
    Each local_path is explicit author/reviewer output already compared with
    the published tree. Existing immutable receipts supply the commit/tree;
    this application does not manufacture or infer either identifier.
    """
    binding=read(path)
    require(binding.get('repository')==REPOSITORY, 'Wrong publication repository.')
    commit=pinned_commit(binding.get('commit'))
    tree=binding.get('tree',{})
    pinned_commit(tree.get('sha'))
    require(tree.get('truncated') is False and isinstance(tree.get('tree'),list),
            'A complete actual publication tree is required.')
    entries={item['path']:item for item in tree['tree']}
    verified=[]
    for item in binding.get('files',[]):
        relative=PurePosixPath(item['path'])
        require(not relative.is_absolute() and '..' not in relative.parts,
                'Publication artifact path must stay inside the repository.')
        require(item['path'] in entries and entries[item['path']]['type']=='blob',
                'Published tree does not contain declared artifact: '+item['path'])
        data=Path(item['local_path']).read_bytes()
        require(blob(data)==entries[item['path']]['sha'],
                'Artifact bytes do not match actual published blob: '+item['path'])
        require(hashlib.sha256(data).hexdigest()==item['sha256'],
                'Artifact bytes do not match reviewed SHA256: '+item['path'])
        record=copy.deepcopy(item)
        record.update(commit=commit,blob_sha=blob(data))
        verified.append(record)
    require(verified, 'Publication binding must contain verified evidence files.')
    return commit,verified


def bind_proof(candidate, proof_commit, publications, accepted=False):
    """Bind genuine published science; accounting-only increment stays zero."""
    pinned_commit(proof_commit)
    require(proof_commit!=INPUT_COMMIT, 'The new proof cannot be the unchanged input assessment.')
    require(candidate['scoring_revision']['review_status']=='pending'
            and candidate['scoring_revision'].get('accepted_proof_commit') is None,
            'Bind from a fresh prepared candidate, not an already credited result.')
    roles={item['role'] for item in publications}
    require({'proof','analytic_review','scope_review','criterion','criterion_review'}<=roles,
            'Published proof, analytic review, scope application, criterion and distinct criterion review are required.')
    require(any(item['role']=='proof' and item['commit']==proof_commit for item in publications),
            'The requested proof commit does not contain the verified complete proof.')
    require(not accepted or 'implementation_review' in roles,
            'An accepted map also requires a published distinct implementation review.')
    result=copy.deepcopy(candidate)
    existing={item['id'] for item in result['evidence']}
    references=[]
    review_references=[]
    for item in publications:
        require(item['kind'] in {'proof_note','scope_review','finite_certificate','status_note'},
                'Invalid declared evidence kind.')
        if item['role']=='criterion':
            require(item['kind']=='status_note', 'The criterion proposal is a status note, not a proof or distinct review.')
        if item['role']=='proof':
            require(item['kind']=='proof_note', 'The complete proof must be a proof note.')
        if item['role'].endswith('review'):
            require(item['kind']=='scope_review', 'A review must retain its distinct review kind.')
        identifier=item['commit']+':'+item['path']
        if identifier not in existing:
            result['evidence'].append({
                'id':identifier,'path':item['path'],'commit':item['commit'],
                'blob_sha':item['blob_sha'],'availability':'open_pull_request','pull_request':166,
                'kind':item['kind'],'url':'https://github.com/'+REPOSITORY+'/blob/'+item['commit']+'/'+item['path']})
            existing.add(identifier)
        reference={'source':identifier,'sections':item.get('sections','Complete stated claim and scope'),
                   'scope':item['scope']}
        references.append(reference)
        if item['role'] in {'scope_review','criterion_review','implementation_review'}:
            review_references.append(copy.deepcopy(reference))
    child=tuning(result)['credit_parts'][-1]
    child['routes']['wilson_majorana'].update({
        'status':'complete',
        'closure_note':
            'The separately reviewed complete actual-current theorem supplies every B08.3.6 clause on '
            'the original signed mass cap, all admitted N>=36 and beta>=4. Actual same-current normalization, '
            'complete fractional smoothing, physical short-source lower anchor, spatial-volume cancellation '
            'and both vanishing local moments are counted together as one supplier. No actual signs or '
            'admissible tuned masses are asserted.',
        'closure_evidence':references,
        'hypothesis_checks':[
            'Every original gauge/Majorana field, all four spinor rows, clover leaves and Fock occupations remain.',
            'The whole source and transfer use the same polar unitary; bare multipliers are not identified with untransformed composites.',
            'Explicit complete-current upper and physical short-source lower bounds control the actual normalization; no bare-reference comparison is substituted.',
            'Bounds are uniform in the full original signed mass cap, every 3-divisible N>=36 at t=N/3, and beta>=4, hence every fixed-positive-K0 logarithmic tail.',
            'The complete mixed Ward source, actual signs, common-zero exclusion and original N-scaled residual remain separate unchanged obligations.'],
        'remaining_condition':'',
        'next_action':'Prove the complete actual Ward comparison and remaining common-family signs or admissible controlled-residual tuning.'})
    revision=result['scoring_revision']
    revision.update({
        'review_status':'accepted' if accepted else 'pending',
        'review_evidence':review_references,
        'accepted_proof_commit':proof_commit,
        'accepted_proof_route_atoms':['wilson_majorana:B08.3.6'],
        'new_mathematical_score_increment_rational':exact_routes(Fraction(1,50)),
        'accounting_change_reason':
            'Map1.5.0 preserves the full original B08.3 acceptance and one-fifth budget. The already complete '
            '1/100+1/100 leaves keep their prior credit; the unfinished sign budgets become4/100 each and '
            'the whole admissibility or controlled-residual remainder remains8/100. One separately reviewed '
            'new complete-current normalization and local-transport theorem earns the shared2/100 supplier. '
            'Old evidence alone remains2021/50=40.42; accounting increment0; new mathematical increment1/50; '
            'candidate Wilson1011/25=40.44. Native25/26 and all earlier histories remain. Actual signs, '
            'tuning and the requested40.50 remain unproved; general theta is unassessed.'})
    result['assessment_updates'].append({
        'commit':proof_commit,'previous_assessment':INPUT_COMMIT,
        'change_type':'reviewed_map_1_5_new_complete_current_supplier',
        'summary':revision['accounting_change_reason'],
        'route_point_deltas_rational':exact_routes(Fraction(1,50)),
        'accounting_only_point_deltas_rational':exact_routes(),
        'completed_route_atoms':['wilson_majorana:B08.3.6'],
        'completed_conjunctions_without_extra_credit':[],
        'previous_current_pr_evidence':{'pull_request':166,'commit':INPUT_COMMIT,'state_at_assessment':'open'}})
    errors=manager.validate(result)
    require(not errors, 'Bound candidate failed validation: '+'; '.join(errors))
    require(manager.assess(result)['route_scores']=={'native_original':25,'native_corners':26,
                                                   'wilson_majorana':Fraction(1011,25)},
            'Exact accepted-candidate total must be25/26/40.44.')
    return result


def read_published_proposal(path, publications):
    raw=Path(path).read_bytes()
    require(any(item['role']=='criterion' and item['sha256']==hashlib.sha256(raw).hexdigest()
                and item['blob_sha']==blob(raw) for item in publications),
            'The supplied criterion proposal bytes do not match the actual published criterion artifact.')
    return json.loads(raw,parse_float=Fraction)


def render_ledger(root, ledger):
    (root/'n1/milestones/ledger.json').write_text(manager.exact_json(ledger)+'\n')
    subprocess.run([sys.executable,'-I','-B',str(root/'n1/milestones/manage.py'),'render'],check=True)
    subprocess.run([sys.executable,'-I','-B',str(root/'n1/milestones/manage.py'),'check'],check=True)


def bind_coordination(root, proof_commit, assessment_commit, publications):
    ledger=read(root/'n1/milestones/ledger.json')
    require(ledger['scoring_revision']['review_status']=='accepted',
            'Coordination publication requires the distinctly accepted accounting result.')
    require(ledger['scoring_revision']['accepted_proof_commit']==proof_commit,
            'The requested proof pin differs from the actual accepted ledger.')
    raw=(root/'n1/milestones/assessment.json').read_bytes()
    matches=[item for item in publications if item['role']=='assessment'
             and item['commit']==assessment_commit and item['path']=='n1/milestones/assessment.json']
    require(len(matches)==1 and matches[0]['blob_sha']==blob(raw),
            'A real later commit containing the exact generated assessment is required.')
    project=read(root/'coordination/project.json')
    prior=copy.deepcopy(project)
    source=project['milestone_source']
    source.update(commit=assessment_commit,assessment_blob=blob(raw),proof_commit=proof_commit)
    project['snapshot_date']='2026-11-28'
    row=next(item for item in project['pull_requests'] if item['number']==166)
    previous_row=copy.deepcopy(row)
    row.update(head_sha=assessment_commit,
               title='B08: complete actual-current normalization; reviewed Wilson40.44',
               role='The complete actual-current theorem earns only B08.3.6 for1/50 under reviewed map1.5.0. '
                    'Accounting-only increment0; Wilson1011/25=40.44 and native25/26. '
                    'Actual numerator signs, admissibility, tuned masses and requested40.50 remain unproved. '
                    'This is the actual accounting commit preceding coordination publication.')
    project['assessment_refresh']={
        'change_type':'reviewed_map_1_5_complete_current_supplier',
        'previous_refresh':prior.get('assessment_refresh'),
        'previous_milestone_source':prior['milestone_source'],
        'previous_current_pr_record':previous_row,
        'previous_assessment_blob':prior['milestone_source']['assessment_blob'],
        'current_assessment_blob':blob(raw),
        'accounting_increment_rational':manager.rational_record(0),
        'new_mathematical_increment_rational':manager.rational_record(Fraction(1,50)),
        'historical_assessment_scope':'Original theta-zero routes; complete map1.4 snapshot retained.',
        'expanded_theta_family_assessment':'Unassessed; no transferred or additional credit.',
        'scope':row['role']}
    (root/'coordination/assessment.json').write_bytes(raw)
    (root/'coordination/project.json').write_text(manager.exact_json(project)+'\n')
    subprocess.run([sys.executable,'-I','-B',str(root/'coordination/manage.py'),'render'],check=True)
    subprocess.run([sys.executable,'-I','-B',str(root/'coordination/manage.py'),'check'],check=True)
    (root/'pending_coordination_binding.json').write_text(json.dumps({
        'status':'bound_to_actual_assessment_commit','proof_commit':proof_commit,
        'assessment_commit':assessment_commit,'generated_assessment_blob':blob(raw),
        'exact_assessment_bytes_copied':True},indent=2)+'\n')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repository-root',type=Path,default=HERE.parents[1])
    parser.add_argument('--proof-commit',required=True)
    parser.add_argument('--publication-binding',type=Path,action='append',required=True)
    parser.add_argument('--proposal',type=Path)
    parser.add_argument('--accepted',action='store_true',
                        help='Requires a published implementation_review in the bindings.')
    parser.add_argument('--assessment-commit',
                        help='Second phase only: real published commit containing the generated assessment.')
    args=parser.parse_args()
    root=args.repository_root.resolve()
    pinned_commit(args.proof_commit)
    publications=[]
    for path in args.publication_binding:
        _,files=verify_publication_binding(path)
        publications.extend(files)
    if args.assessment_commit:
        bind_coordination(root,args.proof_commit,pinned_commit(args.assessment_commit),publications)
        return
    require(args.proposal is not None, 'The exact separately reviewed criterion proposal is required.')
    proposal=read_published_proposal(args.proposal,publications)
    archive=root/'n1/milestones/history/map_1_4_0'
    old_raw=(archive/'ledger.json').read_bytes()
    candidate=prepare_candidate(read(archive/'ledger.json'),proposal,old_raw,
                                (archive/'assessment.json').read_bytes())
    candidate['scoring_revision']['criterion_proposal_sha256']=hashlib.sha256(args.proposal.read_bytes()).hexdigest()
    bound=bind_proof(candidate,args.proof_commit,publications,accepted=args.accepted)
    render_ledger(root,bound)
    pending={'status':'awaiting_real_assessment_commit',
             'proof_commit':args.proof_commit,
             'generated_assessment_blob':blob((root/'n1/milestones/assessment.json').read_bytes()),
             'coordination_inputs_unchanged':True,
             'next_step':'Publish the reviewed accounting result, then run with its actual --assessment-commit and verified assessment binding.'}
    (root/'pending_coordination_binding.json').write_text(json.dumps(pending,indent=2)+'\n')


if __name__=='__main__':
    try:
        main()
    except (OSError,KeyError,TypeError,ValueError) as error:
        print('map1.5 application: '+str(error),file=sys.stderr)
        raise SystemExit(1)
