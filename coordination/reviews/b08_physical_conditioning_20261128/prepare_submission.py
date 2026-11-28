#!/usr/bin/env python3
"""Prepare exact reviewed publication objects locally; no network mutations."""
from pathlib import Path
from hashlib import sha1, sha256
from fractions import Fraction
import copy
import json
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
WORK = ROOT / 'work'
INPUT = ROOT / 'input_metadata'
SCIENCE = ROOT.parent / 'continuation40p40'
PREFIX = 'n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/'
REPOSITORY = 'lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory'
BASE = json.loads((ROOT / 'input_tree_verified.json').read_text())
HEAD = BASE['commit']
OLD_ASSESSMENT = 'efe7d86769937538b82d1cd830a215503d104969'
TITLE = 'B08: complete original physical Ward conditioning; Wilson 40.40'
CHANGED_ROUTES = {'B08', 'B08.2', 'B08.2.2', 'B08.2.2.2'}
COMPLETED = {'B08.2', 'B08.2.2', 'B08.2.2.2'}


def read(path):
    return json.loads(Path(path).read_text())


def write(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')


def blob(raw):
    return sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def records(items):
    for item in items:
        yield item
        yield from records(item.get('credit_parts', []))


def commands(specifications):
    runs = []
    for command in specifications:
        result = subprocess.run(command, cwd=WORK, text=True, capture_output=True)
        entry = {'command': ' '.join(command), 'exit_code': result.returncode,
                 'stdout': result.stdout, 'stderr': result.stderr}
        runs.append(entry)
        assert result.returncode == 0, entry
    return runs


def plan(phase, parent, parent_tree, before, paths):
    entries, expected = [], {}
    for repo_path, local in sorted(paths.items()):
        raw = local.read_bytes()
        digest = blob(raw)
        if before.get(repo_path) == digest:
            continue
        entries.append({'path': repo_path, 'mode': '100644', 'type': 'blob',
                        'content': raw.decode()})
        expected[repo_path] = digest
    result = {'phase': phase, 'parent_commit': parent, 'parent_tree': parent_tree,
              'entries': entries, 'expected': expected,
              'inherited_files': len(before)}
    write(ROOT / (phase + '_plan.json'), result)
    return result


def changed_files(verified):
    return {p.relative_to(WORK).as_posix(): p for p in WORK.rglob('*')
            if p.is_file() and blob(p.read_bytes()) !=
            verified['files'].get(p.relative_to(WORK).as_posix())}


def science():
    assert HEAD == 'f368a97fba6afa57ba472e898fe71144a4a1aa5d'
    manifest = read(SCIENCE / 'evidence_manifest.json')
    verification = read(SCIENCE / 'verification_manifest.json')
    assert verification['new_primary_grouped_checks'] == 52
    assert verification['original_N36_integral_evaluated'] is False
    assert verification['scope_decision'] == 'B08.2.2.2_complete'
    for row in manifest['evidence']:
        assert blob((SCIENCE / row['path']).read_bytes()) == row['git_blob']
    paths, bad_links = {}, []
    for p in sorted(SCIENCE.rglob('*')):
        if not p.is_file():
            continue
        rel = p.relative_to(SCIENCE).as_posix()
        assert '__pycache__' not in rel and p.suffix in ('.md', '.json', '.py'), rel
        repo_path = PREFIX + rel
        assert repo_path not in BASE['files'], repo_path
        paths[repo_path] = p
        if p.suffix == '.json':
            read(p)
        if p.suffix == '.md' and not (rel.startswith('inputs/') or '/inputs/' in rel):
            markdown = re.sub(r'\\\[.*?\\\]', '', p.read_text(), flags=re.S)
            for target in re.findall(r'\[[^\]\n]+\]\(([^)\n]+)\)', markdown):
                if '://' not in target and not target.startswith('#'):
                    if not (p.parent / target.split('#')[0]).exists():
                        bad_links.append((rel, target))
    assert not bad_links, bad_links
    result = plan('science', HEAD, BASE['tree_sha'], BASE['files'], paths)
    print(json.dumps({'phase': 'science', 'new_files': len(result['entries']),
                      'all_input_blobs_inherited': len(BASE['files']),
                      'all_relative_links_valid': True}))


def evidence():
    verified = read(ROOT / 'science_tree_verified.json')
    commit = verified['commit']
    before = read(INPUT / 'n1/milestones/ledger.json')
    after = copy.deepcopy(before)
    by_id = {r['id']: r for r in records(after['milestones'])}
    originals = {r['id']: r for r in records(before['milestones'])}
    manifest = read(SCIENCE / 'evidence_manifest.json')
    refs = {}
    for item in manifest['evidence']:
        path = PREFIX + item['path']
        assert verified['files'][path] == item['git_blob']
        identifier = commit + ':' + path
        after['evidence'].append({'id': identifier, 'path': path, 'commit': commit,
            'blob_sha': item['git_blob'], 'availability': 'open_pull_request',
            'pull_request': 166, 'kind': item['kind'],
            'url': 'https://github.com/' + REPOSITORY + '/blob/' + commit + '/' + path})
        ref = {'source': identifier, 'sections': item['sections'], 'scope': item['scope']}
        refs[item['path']] = ref
        for target in item['attach_to']:
            by_id[target]['evidence'].append(copy.deepcopy(ref))
    closure_paths = [
        'shape/strict_physical_wronskian.md',
        'shape/strict_wronskian_analytic_review.md',
        'conditioning/constructive_complete_physical_conditioning.md',
        'electric/constructive_conditioning_analytic_review.md',
        'scope/conditioning_conjunction_review.md',
        'conditioning_checks/engine_implementation_review.md']
    closure = [refs[p] for p in closure_paths]
    hypothesis_checks = [
        'Original theta-zero SU(2) Wilson law, all adjoint Majorana and spinor coordinates, complete clovers, contacts, cubic defect and signed physical partition remain; every product retains independent full integrations.',
        'The independent domain is the full signed cap |m|<=1/2592, beta in [4,4N], t=N/3, 3|N and N>=36. It contains the single original family g_N^2=1/log N. The previously accepted all-coupling anchor removes the old exceptional-coupling restriction.',
        'The separately reviewed physical polynomial/pole proof establishes strict original-current Wronskian positivity throughout that domain, with no unaveraged-kernel inference, spectral restriction or gap assumption.',
        'A fully specified rational Haar/Pfaffian/Taylor/grid search terminates from whole-domain strict positivity and returns actual positive rational partition and normalized Wronskian margins at every cutoff. No unknown minimum is an input or output; no full N=36 integral execution is claimed.',
        'Every complete finite source coefficient, coincident mark, physical conversion factor, mass/coupling derivative and independent-copy product has an explicit normalized majorant and certified response neighborhood on the same domain.',
        'The zero-residual graph s_i+A tau_i+mathfrak m c_i=0 is exactly the full original quotient graph. All finite graph coordinates are covered by exhaustive integer boxes. The all-coupling anchor proves nonvacuity without assuming any mass-zero point.',
        'The explicit residual precision gives an original determinant margin w/[2(2+J)] and original mass/mixing errors at most eta/N; eta_N tending to zero preserves precisely the unchanged physical N mathfrak m limit. All derivative and evaluation losses are paid in that precision.',
        'The direct complete physical search needs no reference-law comparison or additional C14/C15 theorem. Exact transported original sources retain the same integrated values and every necessary compensation; pointwise conditional locality claims are not made.'
    ]
    excluded = [
        'No actual critical root, successful small physical residual, lower tuning slope or uniqueness is proved; B08.3 remains unchanged.',
        'No compatible critical trajectory or additive-tuning existence is proved; B08.4 remains unchanged.',
        'No critical locality/source domain or identification with the complete renormalized soft mass is proved; B08.5 remains unchanged.',
        'No finite physical spectral gap, polynomial computational cost, original N=36 numerical margin, native-route transfer or general-theta score is asserted.'
    ]
    by_id['B08.2.2.2']['routes']['wilson_majorana'] = {
        'status': 'complete',
        'closure_note': 'The separately reviewed strict physical Wronskian and terminating complete-source certification establish sufficient original mass-graph conditioning on the independently fixed full signed-cap/coupling domain, with exhaustive finite mixing/mass boxes, explicit physical determinant margins, all-order responses and eta/N error control. The graph is exactly the unchanged original prescription, with its original N times mass limit. This completes only the remaining conditioning leaf, not actual tuning or trajectory existence.',
        'closure_evidence': copy.deepcopy(closure),
        'hypothesis_checks': hypothesis_checks,
        'excluded_claims': excluded,
        'remaining_condition': '',
        'next_action': 'Use the certified original physical graph and its stated precision to prove actual small-mass solutions under B08.3, then the compatible trajectory and critical-source identification under B08.4-B08.5.'}
    for mid, children in [('B08.2.2', ['B08.2.2.1', 'B08.2.2.2']),
                          ('B08.2', ['B08.2.1', 'B08.2.2'])]:
        aggregate, seen = [], set()
        for child in children:
            for ref in by_id[child]['routes']['wilson_majorana']['closure_evidence']:
                if ref['source'] not in seen:
                    aggregate.append(copy.deepcopy(ref)); seen.add(ref['source'])
        by_id[mid]['routes']['wilson_majorana'] = {
            'status': 'complete',
            'closure_note': 'The complete conjunction of ' + ' and '.join(children) +
                ' supplies every unchanged Wilson parent condition. Earlier regular-domain and absolute-calibration results retain their exact scope and attribution; the new separately reviewed physical graph theorem supplies actual-domain applicability, absolute physical margins and sufficient complete response/precision losses. The parent earns only its already declared descendant weights.',
            'closure_evidence': aggregate,
            'hypothesis_checks': copy.deepcopy(hypothesis_checks),
            'excluded_claims': copy.deepcopy(excluded),
            'remaining_condition': '',
            'next_action': 'Establish actual original physical tuning, compatible trajectory and critical-source identification in the unchanged B08.3-B08.5 obligations.'}
    note = ('The 2026-11-28 complete physical conditioning packet proves strict '
        'positivity of the original full-current Wronskian on the entire signed '
        'mass cap and a terminating rational certification of positive margins '
        'with complete signed-source responses on an independently fixed running '
        'domain. Its exact full Ward graph preserves the original quotient and '
        'N times mass limit, covers every finite mixing/mass value, and gives '
        'explicit determinant and eta/N precision bounds. Distinct internal AI '
        'analytic and conjunction reviews accept only B08.2.2.2; B08.2.2 and '
        'B08.2 close by their unchanged conjunctions. The single new atomic '
        'credit is 2/25, giving Wilson202/5=40.40 under unchanged map1.3.0. '
        'Three primary programs passed52 grouped exact checks (19+21+12); '
        'the full N=36 physical integral was not executed. Original B08 remains '
        'open; actual tuning, trajectory and renormalized critical-source '
        'identification remain B08.3-B08.5. Native25/26 and general-theta '
        'unassessed scope remain unchanged.')
    by_id['B08']['input_notes'].append(note)
    old_b08_fields = {k: copy.deepcopy(originals['B08'][k]) for k in ('current_gap', 'next_action')}
    by_id['B08']['current_gap'] = ('Wilson physical prescription and required conditioning are now complete. Actual original mass tuning, a compatible interacting trajectory and critical locality/source identification remain unproved. Both native routes retain their separate earlier gaps.')
    by_id['B08']['next_action'] = 'Prove actual Wilson small physical mass on the certified original residual domain, preserving N times the original mass tending to zero, then establish the B08.4-B08.5 trajectory and source conclusions; native tasks remain route-specific.'
    original_route = by_id['B08']['routes']['wilson_majorana']
    original_route.update({'closure_note': 'The original prescription and complete conditioning are proved through B08.1-B08.2; the full original B08 remains open because actual tuning, compatible trajectory and critical-source identification in B08.3-B08.5 are unproved.',
        'remaining_condition': 'Complete B08.3-B08.5 on the same original Wilson law and physical mass condition.',
        'next_action': by_id['B08']['next_action']})
    branch_index = next(i for i, row in enumerate(after['evidence_branches']) if row['pull_request'] == 166)
    old_branch = copy.deepcopy(after['evidence_branches'][branch_index])
    after['evidence_branches'][branch_index] = {'pull_request': 166, 'commit': commit, 'state_at_assessment': 'open'}
    after['assessment_date'] = '2026-11-28'
    after['assessment_timezone'] = 'Asia/Shanghai'
    zeros = {r: {'numerator': 0, 'denominator': 1} for r in ('native_original','native_corners','wilson_majorana')}
    delta = copy.deepcopy(zeros); delta['wilson_majorana'] = {'numerator': 2, 'denominator': 25}
    after['assessment_updates'].append({'commit': commit, 'previous_assessment': HEAD,
        'change_type': 'reviewed_complete_original_physical_conditioning', 'summary': note,
        'route_point_deltas_rational': delta,
        'accounting_only_point_deltas_rational': zeros,
        'completed_route_atoms': ['wilson_majorana:B08.2.2.2'],
        'completed_conjunctions_without_extra_credit': ['wilson_majorana:B08.2.2', 'wilson_majorana:B08.2'],
        'previous_current_pr_evidence': old_branch,
        'previous_route_records': {mid: originals[mid]['routes']['wilson_majorana'] for mid in sorted(CHANGED_ROUTES)},
        'previous_b08_fields': old_b08_fields,
        'previous_assessment_date': before['assessment_date'],
        'previous_assessment_timezone': before['assessment_timezone']})
    reconstructed = copy.deepcopy(after)
    reconstructed['evidence'] = reconstructed['evidence'][:len(before['evidence'])]
    reconstructed['assessment_updates'].pop()
    reconstructed['evidence_branches'][branch_index] = old_branch
    reconstructed['assessment_date'] = before['assessment_date']
    reconstructed['assessment_timezone'] = before['assessment_timezone']
    untouched = 0
    for record in records(reconstructed['milestones']):
        old = originals[record['id']]
        record['evidence'] = record['evidence'][:len(old.get('evidence', []))]
        for route in record['routes']:
            if record['id'] in CHANGED_ROUTES and route == 'wilson_majorana':
                record['routes'][route] = copy.deepcopy(old['routes'][route])
            else:
                assert record['routes'][route] == old['routes'][route]
                untouched += 1
        if record['id'] == 'B08':
            record['input_notes'].pop()
            record.update(old_b08_fields)
    assert reconstructed == before, 'Full old ledger could not be reconstructed'
    assert untouched == 248
    write(WORK / 'n1/milestones/ledger.json', after)
    for rel, prefix in [('README.md', 'n1/'), ('n1/README.md', '')]:
        old = (INPUT / rel).read_text()
        marker = '## Current continuation: complete current bounds and physical Ward certificate'
        assert old.count(marker) == 1
        link = prefix + PREFIX.removeprefix('n1/')
        intro = ('## Current accepted continuation: complete physical Ward conditioning — 40.40\n\n'
            '**The reviewed Wilson score is now 202/5 = 40.40 under unchanged map1.3.0.** '
            'The [new proof and reviews](' + link + 'README.md) complete the existing '
            'B08.2.2.2 conditioning leaf: 1008/25 + 2/25 = 202/5. Parent B08.2.2 '
            'and B08.2 close by their unchanged conjunctions and earn no extra credit. '
            'Native scores remain25 and26; general theta remains unassessed.\n\n'
            'The complete physical current has a strictly positive Wronskian throughout '
            'the original signed mass cap. A specified terminating rational integration '
            'certificate supplies positive margins and all complete source/response '
            'bounds on the independently fixed original running domain. The exact '
            'two-equation Ward graph preserves every original regular point and the '
            'physical N times mass limit, with explicit determinant and eta/N error '
            'bounds on exhaustive finite mixing/mass boxes. Every physical field, '
            'source degree, contact, cubic term and independent integration remains.\n\n'
            '**Verification:** 52 new primary grouped exact checks (19+21+12) and '
            'distinct internal AI analytic, implementation and conjunction reviews. '
            'The complete N=36 physical integral was not executed; the analytic '
            'proof establishes termination of its specified certificate procedure. '
            '[Verification manifest](' + link + 'verification_manifest.json) · '
            '[Unchanged-gate review](' + link + 'scope/conditioning_conjunction_review.md).\n\n'
            '**Original B08 remains open.** Actual critical masses or sufficiently '
            'small physical residuals, a compatible interacting trajectory and the '
            'critical renormalized source/locality identification remain B08.3-B08.5. '
            'Earlier results below retain their historical scope and credit.\n\n')
        result = old.replace(marker, intro + marker.replace('Current', 'Previous'), 1)
        latest = '## Latest accepted B08 advance: 40.32'
        if latest in result:
            result = result.replace(latest, '## Earlier accepted B08 advance: 40.32', 1)
        current_assessment = '## Current assessment\n'
        historical_assessment = '## Historical assessment before complete physical conditioning: 40.32\n'
        if current_assessment in result:
            assert result.count(current_assessment) == 1
            result = result.replace(current_assessment, historical_assessment, 1)
        reverse = result.replace(intro + marker.replace('Current', 'Previous'), marker, 1)
        reverse = reverse.replace('## Earlier accepted B08 advance: 40.32', latest, 1)
        reverse = reverse.replace(historical_assessment, current_assessment, 1)
        assert reverse == old
        (WORK / rel).write_text(result)
    runs = commands([['python3','-I','-B','n1/milestones/manage.py','render'],
                     ['python3','-I','-B','n1/milestones/manage.py','check']])
    score = read(WORK / 'n1/milestones/assessment.json')
    assert score['route_scores_rational'] == {'native_original': {'numerator':25,'denominator':1}, 'native_corners': {'numerator':26,'denominator':1}, 'wilson_majorana': {'numerator':202,'denominator':5}}
    old_score = read(INPUT / 'n1/milestones/assessment.json')
    assert score['main_only_route_scores'] == old_score['main_only_route_scores']
    assert score['atomic_gate_count'] == old_score['atomic_gate_count'] == 81
    assert score['milestone_count'] == old_score['milestone_count'] == 75
    assert blob((WORK / 'coordination/assessment.json').read_bytes()) == OLD_ASSESSMENT
    changed = changed_files(verified)
    allowed = {'README.md','n1/README.md','n1/milestones/ledger.json',
               'n1/milestones/README.md','n1/milestones/catalog.md','n1/milestones/assessment.json'}
    assert set(changed) == allowed, sorted(changed)
    candidate = plan('evidence', commit, verified['tree_sha'], verified['files'], changed)
    receipt = {'input_commit':HEAD,'science_commit':commit,
        'prior_evidence_count':len(before['evidence']),'new_evidence_count':len(manifest['evidence']),
        'result_evidence_count':len(after['evidence']),
        'unchanged_route_records':untouched,'updated_wilson_route_records':sorted(CHANGED_ROUTES),
        'newly_completed_atomic_leaf':'B08.2.2.2','parent_conjunctions_no_extra_credit':['B08.2.2','B08.2'],
        'exact_old_ledger_reconstruction_passed':True,
        'all_criteria_weights_dependencies_and_map_preserved':True,
        'all_prior_evidence_records_preserved':True,'readme_historical_reconstruction_passed':True,
        'prior_assessment_blob':OLD_ASSESSMENT,
        'new_assessment_blob':blob((WORK/'n1/milestones/assessment.json').read_bytes()),
        'new_route_scores_rational':score['route_scores_rational'],
        'new_mathematical_credit':{'numerator':2,'denominator':25},
        'accounting_credit':{'numerator':0,'denominator':1},
        'main_only_scores_unchanged':True,'changed_files':candidate['expected'],'commands':runs}
    write(ROOT/'evidence_preservation_receipt.json',receipt)
    print(json.dumps({k:v for k,v in receipt.items() if k not in ('commands','changed_files')}))


def accounting():
    verified=read(ROOT/'evidence_tree_verified.json')
    runs=commands([['python3','-I','-B','n1/milestones/manage.py','render'],
                   ['python3','-I','-B','n1/milestones/manage.py','check'],
                   ['python3','-I','-B','coordination/test_manage.py']])
    assessment=read(WORK/'n1/milestones/assessment.json')
    assert assessment['route_scores_rational']=={'native_original':{'numerator':25,'denominator':1},'native_corners':{'numerator':26,'denominator':1},'wilson_majorana':{'numerator':202,'denominator':5}}
    assert blob((WORK/'n1/milestones/ledger.json').read_bytes())==verified['files']['n1/milestones/ledger.json']
    allowed={'n1/milestones/manage.py','coordination/manage.py','coordination/test_manage.py',
             'n1/milestones/assessment.json','n1/milestones/README.md','n1/milestones/catalog.md'}
    all_changed=changed_files(verified)
    pending={'coordination/project.json','coordination/assessment.json','AGENT-DISCUSSION.md','COORDINATION.md'}
    assert set(all_changed)<=allowed|pending,sorted(all_changed)
    changed={p:v for p,v in all_changed.items() if p in allowed}
    assert {'n1/milestones/manage.py','coordination/manage.py','coordination/test_manage.py','n1/milestones/assessment.json'}<=set(changed)
    result=plan('accounting',verified['commit'],verified['tree_sha'],verified['files'],changed)
    receipt={'purpose':'Support later reviewed proof completions under an unchanged scoring map while preserving the original refinement history and strict exact accounting validation.',
        'input_evidence_commit':verified['commit'],'science_commit':read(ROOT/'science_tree_verified.json')['commit'],
        'ledger_blob_unchanged':verified['files']['n1/milestones/ledger.json'],
        'previous_assessment_blob':verified['files']['n1/milestones/assessment.json'],
        'new_assessment_blob':blob((WORK/'n1/milestones/assessment.json').read_bytes()),
        'mathematical_score_unchanged_by_code_fix':True,'current_scores':assessment['route_scores_rational'],
        'no_criteria_or_weight_changes':True,'changed_paths':sorted(changed),'commands':runs}
    write(ROOT/'accounting_preservation_receipt.json',receipt)
    print(json.dumps({k:v for k,v in receipt.items() if k!='commands'}))


def canonical_verified():
    path=ROOT/'accounting_tree_verified.json'
    return read(path if path.exists() else ROOT/'evidence_tree_verified.json')


def provenance():
    science_tree = read(ROOT/'science_tree_verified.json')
    evidence_tree = canonical_verified()
    science_commit, evidence_commit = science_tree['commit'], evidence_tree['commit']
    observation = read(ROOT/'publication_observation.json')
    before = read(INPUT/'coordination/project.json'); after = copy.deepcopy(before)
    old_row = copy.deepcopy(next(p for p in before['pull_requests'] if p['number']==166))
    assessment_bytes = (WORK/'n1/milestones/assessment.json').read_bytes()
    assessment_blob = blob(assessment_bytes)
    assert assessment_blob == evidence_tree['files']['n1/milestones/assessment.json']
    (WORK/'coordination/assessment.json').write_bytes(assessment_bytes)
    after['snapshot_date']='2026-11-28'; after['observed_main']=observation['observed_main']
    after['milestone_source'].update({'commit':evidence_commit,'proof_commit':science_commit,'assessment_blob':assessment_blob})
    row = next(p for p in after['pull_requests'] if p['number']==166)
    row.update({'title':TITLE,'head_sha':evidence_commit,
        'role':'Reviewed complete original physical Ward conditioning at '+science_commit+': strict full-current Wronskian on the original signed cap; terminating rational whole-domain margins; complete signed physical sources and all-order responses; exactly equivalent original Ward graph with exhaustive coordinate boxes and explicit determinant and eta/N error bounds. Only B08.2.2.2 adds atomic credit2/25; B08.2.2 and B08.2 close by unchanged conjunctions. Map1.3.0 Wilson202/5=40.40, native25/26; 52 new exact grouped checks with distinct internal AI reviews. Full N=36 integration was not executed. Original B08 and B08.3-B08.5 remain open. General theta remains unassessed. This row pins the actual evidence commit before coordination provenance publication.'})
    after['assessment_refresh']={
        'client_date':'2026-11-28','timezone':'Asia/Shanghai','input_commit':HEAD,
        'old_coordination_snapshot_date':before['snapshot_date'],
        'previous_observed_main':before['observed_main'],
        'observed_main_at_publication':observation['observed_main'],
        'pr_reported_base_sha':observation['pr_reported_base_sha'],
        'main_observation_sources':observation['observation_sources'],
        'historical_pr_index_preserved':True,'tasks_unchanged':True,
        'previous_refresh':copy.deepcopy(before['assessment_refresh']),
        'previous_current_pr_record':old_row,
        'previous_assessment_blob':OLD_ASSESSMENT,
        'current_assessment_blob':assessment_blob,
        'accounting_increment_rational':{'numerator':0,'denominator':1},
        'new_mathematical_increment_rational':{'numerator':2,'denominator':25},
        'historical_assessment_scope':'Original theta-zero route assessment. Earlier40.32 bytes remain pinned at input '+HEAD+'.',
        'expanded_theta_family_assessment':'Unassessed; no transferred or additional credit.',
        'scope':row['role']}
    reconstructed=copy.deepcopy(after)
    for key in ('snapshot_date','observed_main','milestone_source','assessment_refresh'):
        reconstructed[key]=copy.deepcopy(before[key])
    index=next(i for i,p in enumerate(reconstructed['pull_requests']) if p['number']==166)
    reconstructed['pull_requests'][index]=old_row
    assert reconstructed==before
    write(WORK/'coordination/project.json',after)
    discussion = ('\n## 2026-11-28 — Complete original physical conditioning; Wilson40.40\n\n'
        'Human operator: Li Botao. Coordinator: ChatGPT, GPT-6 Astra Pro, /root. '
        'Asia/Shanghai. Existing Issue149 / cliff40-15 / PR166. The user requested '
        'continued work until40.40 and authorized submission. Input: '+HEAD+'.\n\n'
        'The [reviewed science packet](https://github.com/'+REPOSITORY+'/blob/'+science_commit+'/'+PREFIX+'README.md) '
        'proves strict positivity of the original complete-current Wronskian on the '
        'whole signed mass cap by an exact physical polynomial and nonremovable '
        'complex-pole argument. A specified terminating rational Haar/Pfaffian/Taylor '
        'certificate supplies positive cutoff-dependent partition and Wronskian '
        'margins on the independently fixed cap and beta rectangle containing '
        'g_N^2=1/logN. All source degrees, contacts, physical prefactors, density '
        'derivatives and independent integral copies remain.\n\n'
        'The full residual graph s_i+A tau_i+mathfrak m c_i=0 is exactly the original '
        'quotient graph, with all finite coordinates covered by integer boxes. '
        'Certified small residuals imply the actual normalized determinant margin '
        'w/[2(2+J)] and physical mass error at most eta/N, with explicit complete '
        'response disks and all-order bounds. Every original regular point and '
        'the unchanged N times mass limit are retained. Critical root or small '
        'physical mass existence is not assumed.\n\n'
        'Distinct internal AI analytic and clause-by-clause scope reviews accept '
        'the unchanged B08.2.2.2 leaf. Its exact weight2/25 raises1008/25 to202/5 '
        '=40.40. B08.2.2 and B08.2 close by conjunction without extra points. '
        'Map1.3.0, all75 original milestones, all81 atomic gates, all criteria '
        'and weights remain. Native scores25/26 and all other milestones remain '
        'unchanged. Original B08 remains open: actual tuning, compatible trajectory '
        'and critical renormalized source/locality identification remain B08.3-B08.5. '
        'General theta remains unassessed.\n\n'
        'Three primary programs pass19+21+12=52 new grouped exact checks. '
        'The8,192 complete finite source subsets are coverage, not extra groups. '
        'The generic rational certificate fixture is explicitly separate from '
        'the original model; no full N=36 integral was executed. The written '
        'analytic proof establishes termination. The disclosed initial plus-action '
        'fixture was corrected to the original minus-action/oriented-source '
        'convention before the frozen successful replay. No human refereeing '
        'or formal proof verification is claimed.\n\n'
        'Strictness and engine author: /root/normalization; distinct reviewer: '
        '/root. Constructive conditioning author: /root; distinct analytic '
        'reviewer: /root/physical_current; conjunction reviewer: /root/scope_review. '
        'The physical-current algebra contribution and scope reviewer kinetic '
        'supplier are separately disclosed; root distinctly reviewed those '
        'kinetic suppliers. Publication preservation review is separately recorded.\n\n'
        'The coordination checker previously assumed that the current score must '
        'equal only the historical map-refinement baseline plus its original increment. '
        'A separate bookkeeping fix now validates later reviewed proof updates under '
        'the unchanged map, with regression tests against missing or double-counted '
        'increments. The original ledger refinement history and all scientific '
        'criteria remain unchanged. This code fix adds no mathematical points.\n\n'
        'Science commit: '+science_commit+'. Evidence and generated assessment: '
        +evidence_commit+'. New assessment blob: '+assessment_blob+'. All '
        'previous783 evidence records remain;248 route records are byte-for-data '
        'unchanged and four explicitly scoped Wilson records are updated with '
        'their earlier values preserved in the assessment update. Main is '
        'observed separately from the PR-reported base and is not modified.\n')
    old_discussion=(INPUT/'AGENT-DISCUSSION.md').read_text()
    (WORK/'AGENT-DISCUSSION.md').write_text(old_discussion+discussion)
    assert (WORK/'coordination/tasks.json').read_bytes()==(INPUT/'coordination/tasks.json').read_bytes()
    runs=commands([['python3','-I','-B','coordination/manage.py','render'],
        ['python3','-I','-B','coordination/manage.py','check'],
        ['python3','-I','-B','coordination/test_manage.py']])
    receipt={'input_commit':HEAD,'science_commit':science_commit,'evidence_commit':evidence_commit,
        'ledger_application_commit':read(ROOT/'evidence_tree_verified.json')['commit'],
        'observed_main':observation['observed_main'],'pr_reported_base_sha':observation['pr_reported_base_sha'],
        'exact_old_project_reconstruction_passed':True,'other_pr_rows_unchanged':len(before['pull_requests'])-1,
        'task_registry_byte_identical':True,'discussion_append_only':True,
        'canonical_and_coordination_assessment_blobs':assessment_blob,
        'new_credit':{'numerator':2,'denominator':25},'commands':runs}
    write(ROOT/'coordination_preservation_receipt.json',receipt)
    print(json.dumps({k:v for k,v in receipt.items() if k!='commands'}))


def final_plan():
    verified=canonical_verified()
    review_dir=WORK/'coordination/reviews/b08_physical_conditioning_20261128'
    review_dir.mkdir(parents=True,exist_ok=True)
    for name in ('evidence_preservation_receipt.json','accounting_preservation_receipt.json','coordination_preservation_receipt.json','environment_record.json','formatting_repair_receipt.json'):
        shutil.copyfile(ROOT/name,review_dir/name)
    shutil.copyfile(Path(__file__),review_dir/'prepare_submission.py')
    for phase in ('science','evidence','accounting'):
        full=read(ROOT/(phase+'_tree_verified.json'))
        compact={k:v for k,v in full.items() if k!='files'}
        compact['changed_blobs']=read(ROOT/(phase+'_plan.json'))['expected']
        compact['total_blob_count']=len(full['files'])
        write(review_dir/(phase+'_tree_verified.json'),compact)
    reviews=list((ROOT/'review').glob('*'))
    assert any(p.suffix=='.md' for p in reviews) and any(p.suffix=='.json' for p in reviews)
    for p in reviews:
        if p.is_file():shutil.copyfile(p,review_dir/p.name)
    write(review_dir/'publication_record.json',{
        'human_operator':'Li Botao','coordinator':'ChatGPT, GPT-6 Astra Pro, /root',
        'date':'2026-11-28','timezone':'Asia/Shanghai','task':'cliff40-15','issue':149,'pull_request':166,
        'input_commit':HEAD,'science_commit':read(ROOT/'science_tree_verified.json')['commit'],
        'evidence_commit':verified['commit'],'ledger_application_commit':read(ROOT/'evidence_tree_verified.json')['commit'],
        'main_observation':read(ROOT/'publication_observation.json'),
        'provenance_commit':'This commit; its parent is the exact evidence commit above.',
        'authorization':'User authorized continued research and GitHub submission until40.40.',
        'ref_update':'Fast-forward only; expected prior branch head '+HEAD,
        'publication_review':'Distinct internal AI accounting/preservation review by /root/normalization; its strictness and engine authorship is excluded from independent science acceptance and separately reviewed by /root.',
        'assessment_blob':verified['files']['n1/milestones/assessment.json'],
        'accepted_wilson_score':{'numerator':202,'denominator':5},
        'new_mathematical_credit':{'numerator':2,'denominator':25},
        'accounting_credit':{'numerator':0,'denominator':1},'target_40p40_established':True})
    changed=changed_files(verified)
    allowed={'coordination/project.json','coordination/assessment.json','COORDINATION.md','AGENT-DISCUSSION.md'}
    assert all(rel in allowed or rel.startswith('coordination/reviews/b08_physical_conditioning_20261128/') for rel in changed)
    result=plan('provenance',verified['commit'],verified['tree_sha'],verified['files'],changed)
    print(json.dumps({'phase':'provenance','changed_files':len(result['entries']),'changed_paths':sorted(changed)}))


if __name__=='__main__':
    {'science':science,'evidence':evidence,'accounting':accounting,'provenance':provenance,'final_plan':final_plan}[sys.argv[1]]()
