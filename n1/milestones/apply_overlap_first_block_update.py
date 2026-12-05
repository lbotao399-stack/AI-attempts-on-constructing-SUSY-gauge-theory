#!/usr/bin/env python3
"""Prepare the same-map first physical overlap block assessment from pinned reviews."""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction
from hashlib import sha1, sha256
import importlib.util
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('milestone_manager', HERE / 'manage.py')
manager = importlib.util.module_from_spec(spec)
spec.loader.exec_module(manager)
R = 'adjoint_overlap'
BASE = 'a32d7659de7c3e58b67314751b510d40df8141e0'
REVIEWS = {'C01','C02','C03','C04','C09','E03'}
PACKET_DIGEST = 'fb664c9a004a06749b64433c0eb1ff89084759ad7f61e881b948881c41d79cf4'
MAIN_PIN = '7e29e6bac07ac0f74df05908bc2b79a8cc87256c'
MAIN_TREE_PIN = '1aceb4e2a369553a14aad718ff84c612ef8ebf65'
EXPECTED = {'native_original': 25, 'native_corners': 26, 'wilson_majorana': Fraction(1012,25), R: 20}
SHA = re.compile(r'[0-9a-f]{40}')

def need(cond, what):
    if not cond:
        raise ValueError(what)

def blob(raw):
    return sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()

def exact_load(p):
    return json.loads(Path(p).read_bytes(), parse_float=Fraction)

def build(before_raw, packet, blobs, assessed_main, main_tree):
    need(blob(before_raw) == BASE, 'The reviewed overlap-20 input bytes changed; rebuild against a fresh assessment.')
    need((assessed_main,main_tree)==(MAIN_PIN,MAIN_TREE_PIN), 'Wrong hosted main and tree pins.')
    before = json.loads(before_raw, parse_float=Fraction)
    need(not manager.validate(before), 'Existing manager rejected the input.')
    expected = manager.assess(before)
    need(expected['route_scores'] == EXPECTED and expected['assessment_state'] == 'reviewed', 'Unexpected input assessment.')
    after = deepcopy(before)
    route_ids = set(EXPECTED)
    chosen = set(packet['gates'])
    need(chosen == REVIEWS, 'Exactly the six individually accepted first-block gates are required.')
    need(sha256((json.dumps(packet, ensure_ascii=False, indent=2)+'\n').encode()).hexdigest() == PACKET_DIGEST,
         'Changed exact browser-independent packet content or order.')
    need(packet['pull_request'] == 268, 'Wrong exact research-source branch.')
    need(packet['map_version'] == before['map_version'] == '1.6.0', 'Old map must stay exactly 1.6.0.')
    need(packet['original_grade'] == 20, 'Expected original route grade 20.')
    before_rows = {row['id']: row for row in before['milestones']}
    after_rows = {row['id']: row for row in after['milestones']}
    sources, raw_by_id = {}, {}
    old_ids = {src['id'] for src in before['evidence']}
    for src in packet['sources']:
        commit, path, kind = [src[k] for k in ('commit', 'path', 'kind')]
        evidence_id = commit+':'+path
        need(SHA.fullmatch(commit) and SHA.fullmatch(src['blob_sha']), 'Git pins must be real-commit syntax.')
        need(path.startswith('n1/research/openai_november_reproduction_20261201/overlap/') 
             and Path(path).name == src['filename'] and kind in {'proof_note','scope_review'}, 'Unexpected source path/kind.')
        need(evidence_id not in sources and evidence_id not in old_ids, 'Duplicate source.')
        raw = (blobs / commit / src['filename']).read_bytes()
        need(blob(raw) == src['blob_sha'] and sha256(raw).hexdigest() == src['sha256'], 'Published source byte mismatch: '+path)
        raw_by_id[evidence_id] = raw.decode('utf-8')
        sources[evidence_id] = {'id': evidence_id, 'path': path, 'commit': commit, 'blob_sha': src['blob_sha'],
            'availability': 'open_pull_request', 'pull_request': 268, 'kind': kind,
            'url': 'https://github.com/'+before['repository']+'/blob/'+commit+'/'+path}
    seen = set()
    previous_pin = assessed_main
    for block in packet['updates']:
        gates = block['gates']; review_id = block['review']
        need(gates and len(set(gates)) == len(gates) and set(gates) <= chosen - seen, 'Duplicate or unapproved gate.')
        review = sources[review_id]
        need(review['kind'] == 'scope_review' and review['commit'] == block['commit'], 'Wrong review checkpoint.')
        need(all(g in raw_by_id[review_id] for g in gates), 'Pinned review does not name every gate.')
        seen.update(gates)
        for gate in gates:
            row = after_rows[gate]
            entry = row['routes'][R]
            proof_ids = packet['gates'][gate]['proofs']
            need(entry['status'] in ('open','partial','blocked') and row['weight'] == 1 and 'credit_parts' not in row, 'Already credited or not a unit atomic gate.')
            need(row.get('route_acceptance',{}).get(R,row['acceptance']) == row['acceptance'], 'No alternate overlap rubric.')
            need(proof_ids and len(proof_ids)==len(set(proof_ids)), 'Exact proof ids required.')
            need(all(sources[p]['kind']=='proof_note' and sources[p]['commit'] in raw_by_id[review_id] for p in proof_ids), 'Review does not pin its exact proof checkpoint.')
            desc = packet['gates'][gate]
            ref = [{'source': p, 'sections': desc['sections'], 'scope': desc['result']} for p in proof_ids]
            ref += [{'source': review_id, 'sections': gate+' literal acceptance and independent replay',
                     'scope': 'Distinct internal analytic scope review tied to the exact research bytes.'}]
            old_refs = deepcopy(entry.get('closure_evidence', []))
            row['routes'][R] = {'status':'complete', 'closure_note':desc['result'],
                'closure_evidence':ref, 'hypothesis_checks':desc['hypotheses'],
                'excluded_claims':desc['exclusions'], 'next_action': desc['next']}
            for e in old_refs + ref:
                if e not in row['evidence']:
                    row['evidence'].append(e)
        after['assessment_updates'].append({'commit': block['commit'], 'previous_assessment': previous_pin,
             'change_type':'reviewed_overlap_'+'_'.join(gates)+'_new_mathematical_proofs',
             'summary':'Proof-only update from byte-pinned open draft PR #268, unchanged literal unit atoms '+', '.join(gates)+'.',
             'route_point_deltas_rational':{r: manager.rational_record(len(gates) if r==R else 0) for r in sorted(route_ids)},
             'accounting_only_point_deltas_rational':{r: manager.rational_record(0) for r in sorted(route_ids)},
             'completed_route_atoms':[R+':'+g for g in gates]})
        previous_pin=block['commit']
    need(seen == chosen, 'Not every independently reviewed gate was recorded exactly once.')
    after['evidence'].extend(sources.values())
    after['assessed_main'] = assessed_main
    after['assessed_main_tree'] = main_tree
    after['route_assessment_scopes'][R].update(assessed_main=assessed_main, latest_scope_review_commit=previous_pin)
    after['review_scope'] += (' The first-block overlap packet adds only separately reviewed original unit atoms '
                              + ', '.join(sorted(chosen)) + ' from draft PR #268. All new evidence is labeled open pull request.'
                              ' No claim of critical tuning, interacting continuum or joint reflection positivity follows.')
    allowed_global = {'evidence','assessed_main','assessed_main_tree','assessment_updates','route_assessment_scopes','review_scope','milestones'}
    need(all(after[k] == before[k] for k in before.keys()-allowed_global), 'Nonauthorized global edit.')
    need(after['evidence'][:len(before['evidence'])] == before['evidence'], 'Old proof evidence modified.')
    need(after['assessment_updates'][:len(before['assessment_updates'])] == before['assessment_updates'], 'Old score history modified.')
    need(all(after['route_assessment_scopes'].get(r)==before['route_assessment_scopes'].get(r) for r in route_ids-{R}), 'Non-overlap route scope edit.')
    for g, row in before_rows.items():
        new = after_rows[g]
        if g not in chosen:
            need(new == row, 'Unreviewed gate changed: '+g)
        else:
            need(all(new[k] == v for k,v in row.items() if k not in ('routes','evidence')), 'Gate criterion changed: '+g)
            need(all(new['routes'][r] == row['routes'][r] for r in route_ids-{R}), 'Other route edited: '+g)
    errors = manager.validate(after)
    need(not errors, 'Existing manager rejected candidate: '+repr(errors))
    a = manager.assess(after)
    need(a['route_scores'] == EXPECTED | {R:20+len(chosen)}, 'Fractional post-scores are wrong.')
    need(a['main_only_route_scores'] == expected['main_only_route_scores'], 'Open proof took main-only credit.')
    need(a['headline_score'] == Fraction(1012,25) and a['cross_route_coverage'] == expected['cross_route_coverage'], 'Routes were mixed or headline edited.')
    need((a['milestone_count'],a['atomic_gate_count'],a['total_points'])==(75,86,100), 'Rubric changed.')
    return after

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--input-ledger', type=Path, default=HERE/'ledger.json')
    parser.add_argument('--packet', type=Path, required=True)
    parser.add_argument('--source-dir',type=Path,required=True)
    parser.add_argument('--assessed-main',required=True)
    parser.add_argument('--assessed-main-tree',required=True)
    parser.add_argument('--output-dir',type=Path,required=True)
    args=parser.parse_args()
    need(not args.output_dir.exists() or not any(args.output_dir.iterdir()), 'Select an empty work output.')
    ledger=build(args.input_ledger.read_bytes(),exact_load(args.packet),args.source_dir,args.assessed_main,args.assessed_main_tree)
    args.output_dir.mkdir(parents=True,exist_ok=True)
    for name, s in {'ledger.json': manager.exact_json(ledger)+'\n', **manager.products(ledger)}.items():
        (args.output_dir/name).write_text(s, encoding='utf-8')
    print(manager.exact_json(manager.assess(ledger)['route_scores']))

if __name__=='__main__':
    main()
