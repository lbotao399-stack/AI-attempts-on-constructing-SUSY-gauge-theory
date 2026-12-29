"""Map 1.13.0 append-only grade reassessment, no new completion claims.

The plan is the approved local proposal, not itself a publication.  The source
and implementation receipts are independently verified in the pin module.
"""
from __future__ import annotations
import copy
import runpy
from fractions import Fraction as F
from pathlib import Path

VERSION='1.13.0'
ROUTE='adjoint_overlap'
WEIGHTS={'D04.2':F(4,5),'D07.2':F(4,5),'D10.2':F(8,5),'E09':F(1),'E11':F(1),'F01':F(1)}
MAIN={'commit':'22f2540e8a02c5f8868e7d11b88dc50c0c5981b6','tree':'4b0a883eba32831ff115c425c633c2c1834b0562'}
PLAN_BLOB='fddb250eafe296d8d5391dd9bd6233a43b26f40d'
BASE_PINS={'ledger.json':'d0211bca7fc5ae5ad32ab665b30d654d1ef4fca1',
           'assessment.json':'e7e0b1e3f188b5c5e3974c470a75c2c2e62566a5',
           'project.json':'e83a75a60854c588eeda91c6d50073b834923ee1'}
AUTHOR='OpenAI Dot (GPT-6 family) /root/fractional_replay_design'
REASON='Six cross-family reviewed non-default partial grades on the existing four-axis antiperiodic overlap route; no criterion, status, weight, or completed-weight change.'
PROOF_SECTIONS={
    'overlap_composite_products_dec25.md':'Theorems 2, 4, 5; §4; (16), (18)',
    'overlap_antiperiodic_tags_dec25.md':'§§3–6; Theorems 1–3',
    'overlap_antiperiodic_common_dec25.md':'§1; §4',
    'overlap_supercurrent_separated_dec25.md':'Theorems 3–4; (18)',
    'overlap_supercharge_action_dec25.md':'Theorem 4',
    'overlap_physical_charges_dec25.md':'Theorems 1–4; Lemma 2; §§2–7',
    'overlap_energy_bounds_dec25.md':'Theorems 2–5; (16)–(20)',
    'overlap_clustered_sectors_dec25.md':'Theorems 1–2; §6',
}

def require(condition,msg):
    if not condition: raise ValueError(msg)

def baseline(api,name):
    return api['pinned_document'](api['HERE']/'history/map_1_12_0'/name, BASE_PINS[name])

def plan(api):
    return api['pinned_document'](api['HERE']/'overlap_partial_grade_1_13.json', PLAN_BLOB)

def pins(api):
    return runpy.run_path(str(api['HERE']/'partial_grade_published_pin.py'))

def replay(api, *, candidate=False, receipt=True):
    old=baseline(api,'ledger.json'); prior_assessment=baseline(api,'assessment.json')
    proposal=plan(api)
    require(old['map_version']==prior_assessment['map_version']=='1.12.0','wrong frozen predecessor')
    require(proposal['local_only'] is True and proposal['frozen']=={
        'map':'1.12.0','ledger_blob':BASE_PINS['ledger.json'],'assessment_blob':BASE_PINS['assessment.json']},
        'plan names a different baseline')
    require(proposal['source_main']==MAIN['commit'],'wrong proof-source main')
    pin_api=pins(api)
    pin_api['verify_grade_sources'](proposal, MAIN)
    record=pin_api['GRADE_CODE_REVIEW']
    if not candidate and receipt and record is None:
        raise ValueError('Map 1.13.0 implementation review is pending; use explicit --candidate locally')
    require(candidate or receipt,'bare replay requires explicit candidate mode')
    reviewed=not candidate and receipt
    ledger=copy.deepcopy(old); ids={}; held={s['id']:s for s in ledger['evidence']}
    for name, src in proposal['sources'].items():
        sid=src['id']
        require(src['availability']=='assessed_main' and sid==src['commit']+':'+src['path'],'invalid source identity')
        if sid in held:
            require(src==held[sid],'changed frozen source record')
        else:
            require(not any(s['path']==src['path'] and s['blob_sha']==src['blob_sha']
                            and s['availability']=='assessed_main' for s in held.values()),
                    'duplicate previously registered proof bytes')
            ledger['evidence'].append(copy.deepcopy(src)); held[sid]=src
            if src['commit'] not in ledger['main_evidence_commits']:
                ledger['main_evidence_commits'].append(src['commit'])
        ids[name]=sid
    prior=ledger['scoring_revision']
    ledger['scoring_revision_history'].append(copy.deepcopy(prior))
    ledger.update(map_version=VERSION, assessment_date='2026-12-25', assessment_timezone='UTC',
                  assessed_main=MAIN['commit'],assessed_main_tree=MAIN['tree'])
    ledger['scoring_revision']=revision={
        'from_map_version':'1.12.0','to_map_version':VERSION,'kind':'graded_scope_reassessment',
        'date':'2026-12-25','timezone':'UTC','human_operator':'Li Botao','implementation_author':AUTHOR,
        'review_status':'accepted' if reviewed else 'pending','distinct_code_review':'accepted' if reviewed else 'pending',
        'parent_commit':MAIN['commit'],'previous_assessed_main':old['assessed_main'],'source_main':proposal['source_main'],
        'previous_ledger_blob':BASE_PINS['ledger.json'],'previous_assessment_path':'history/map_1_12_0/assessment.json',
        'previous_assessment_blob':BASE_PINS['assessment.json'],'criteria_and_decisions_blob':PLAN_BLOB,
        'previous_route_scores_rational':prior_assessment['route_scores_rational'],
        'previous_main_only_route_scores_rational':prior_assessment['main_only_route_scores_rational'],
        'accounting_change_reason':REASON,'prior_graded_revision':copy.deepcopy(prior),
        'arithmetic_receipt':ids[proposal['arithmetic']],'proof_decisions':[],
    }
    leaves={part['id']:(part,weight) for m in ledger['milestones'] for part,weight in api['atomic_entries'](m)}
    require(len(leaves)==103 and sum((w for _,w in leaves.values()),F(0))==100,'wrong atomic budget')
    decisions=proposal['decisions']
    require(len(decisions)==6 and {d['atom'] for d in decisions}==set(WEIGHTS),'wrong list of reviewed decisions')
    require(proposal['refused']==['D03.2.2','D09','D12'],'wrong refused list')
    for row in decisions:
        atom=row['atom']; part,w=leaves[atom]; state=part['routes'][ROUTE]
        require(w==WEIGHTS[atom]==F(row['weight']) and row['route']==ROUTE and row['status']=='partial'
                and F(row['prior_grade'])==F(1,2) and F(row['grade'])==F(3,4),'invalid reviewed arithmetic')
        require(state['status']=='partial' and api['grade_of'](state)==F(1,2) and api['on_main'](state,held)
                and not any(k in state for k in api['GRADE_FIELDS']),'expected original default partial: '+atom)
        require(row['grade_basis'].strip() and row['reviewer'].strip()
                and row['reviewer_family'].strip().casefold()!=row['author_family'].strip().casefold(),
                'invalid independent grade review')
        require(held[ids[row['review']]]['kind']=='scope_review'
                and row['review_receipt']['commit']==held[ids[row['review']]]['commit'],'scope receipt mismatch')
        require(row['proofs'] and all(held[ids[p]]['kind']=='proof_note' for p in row['proofs']),'missing direct proof')
        def ref(name,sections,scope): return {'source':ids[name],'sections':sections,'scope':scope}
        scope=ref(row['review'],row['review_sections'],'Independent cross-family grade scope review for '+atom)
        refs=[scope,ref(proposal['arithmetic'],'Corrected atomic weights and candidate accounting',
                        'Arithmetic receipt only; no scientific proof or publication')]
        if atom!='F01':
            refs.append(ref(proposal['proposal'],'Sections 1–3; '+atom,'Original author proposal; superseded arithmetic'))
        closure=[ref(p,PROOF_SECTIONS[p],'Proof support within the independently reviewed '+atom+' scope only')
                 for p in row['proofs']]+[scope]
        for item in closure:
            if not any(q['source']==item['source'] for q in state['closure_evidence']):
                state['closure_evidence'].append(item)
        state.update(grade=F(3,4),grade_basis=row['grade_basis'],
                     grade_review={'reviewer':row['reviewer'],'reviewer_family':row['reviewer_family'],
                                   'author_family':row['author_family'],'evidence':refs})
        revision['proof_decisions'].append({'route':ROUTE,'atom':atom,'weight':w,'prior_grade':F(1,2),'grade':F(3,4),
                                            'scope_review':ids[row['review']],'review_receipt':copy.deepcopy(row['review_receipt']),
                                            'status':'partial','prior_status':'partial'})
    # No grade-only decision can complete a gate or change a weight/status.
    changes=api['spin_grade_changes'](old,ledger)
    require(len(changes)==6 and {x['atom'] for x in changes}==set(WEIGHTS)
            and all(x['route']==ROUTE and x['status']==x['previous_status']=='partial' 
                    and x['grade']==F(3,4) and x['previous_grade']==F(1,2) for x in changes),
            'unexpected grade or status change')
    require(sum((x['weight']*(x['grade']-x['previous_grade']) for x in changes),F(0))==F(31,20),
            'wrong exact graded increment')
    if reviewed:
        verified=pin_api['verify_review'](record,plan=proposal)
        pin_api['verify_grade_programs'](verified)
        # The receipt reviews candidate bytes. Reconstruct them without a
        # receipt; the only final change is this review state and receipt.
        bare=copy.deepcopy(ledger)
        bare['scoring_revision'].update(review_status='pending',distinct_code_review='pending')
        checker=api['git_blob']; encoder=api['exact_json']
        for name,content in (('ledger.json',bare),('assessment.json',api['assess'](bare))):
            require(verified['n1/milestones/'+name]==checker((encoder(content)+'\n').encode()),
                    'review read a different candidate '+name)
        revision['implementation_review']=copy.deepcopy(record)
    return ledger

def validate(api,ledger,*,candidate=False):
    try:
        old=baseline(api,'ledger.json'); before=baseline(api,'assessment.json'); project=baseline(api,'project.json')
        errors=api['validate_overlap_spin'](old)
        if errors: return errors
        require((api['exact_json'](api['assess_graded'](old))+'\n').encode()
                ==(api['HERE']/'history/map_1_12_0/assessment.json').read_bytes(),
                'frozen predecessor does not replay byte for byte')
        old_pins=runpy.run_path(str(api['HERE']/'published_pin.py'))
        source=project['milestone_source']; import json
        old_pins['verify'](json.loads((api['HERE'].parents[1]/'coordination/overlap_spin_assessment_pin_1_12.json').read_bytes()),
                           source['commit'],source['assessment_path'],source['assessment_blob'],
                           (api['HERE']/'history/map_1_12_0/assessment.json').read_bytes())
        expected=replay(api,candidate=candidate)
        require(api['exact_json'](ledger)==api['exact_json'](expected),'unexpected change to pinned grade replay')
        after=api['assess_graded'](ledger)
        for route in before['route_scores']:
            delta=F(31,20) if route==ROUTE else F(0)
            require(after['route_scores'][route]==before['route_scores'][route]+delta and
                    after['main_only_route_scores'][route]==before['main_only_route_scores'][route]+delta,
                    'unexpected route score movement')
            require(after['route_credit_breakdown'][route]['completed_weight']==before['route_credit_breakdown'][route]['completed_weight'],
                    'completed-weight changed')
        for name in ('cross_route_coverage','main_only_cross_route_coverage'):
            require(after[name]==before[name]+F(31,20),'wrong exact coverage delta')
        require(after['status_counts']==before['status_counts'] and after['atomic_status_counts']==before['atomic_status_counts'],
                'status counts changed')
        require(after['explicit_grade_count']==6 and after['grade_counts'][ROUTE]['3/4']==6,'wrong fractional grade count')
        return []
    except (KeyError,OSError,AttributeError,ValueError,TypeError,IndexError,StopIteration) as exc:
        return ['grade reassessment: '+str(exc)]
