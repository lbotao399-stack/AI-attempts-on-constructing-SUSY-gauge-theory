#!/usr/bin/env python3
"""Read-only replay and exact file bindings for the PR230 continuation.

The eleven finite method groups do not certify the missing physical
current comparison or actual tuning. No score is changed by this gate.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.metadata
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
REPOSITORY=HERE.parents[4]
INPUT='24f76c47a2763848e40f95aaaa58f7ffc485c0eb'
TREE='2f75db6d0d602b982712ed7fb82e1319ecd95dd0'
WORKFLOW='.github/workflows/b08-bv-joint-remainder-20261129.yml'
PRIMARY=(
    ('staple/complete_joint_staple.py',5),
    ('current/verify_complete_marked_current.py',3),
    ('signed/verify_electric_response_zero_exclusion.py',2),
    ('verify_actual_cutoff_comparison.py',1),
)
REVIEW_PROGRAMS=(
    'reviews/review_joint_tensor_payload.py',
    'reviews/review_actual_cutoff_comparison.py',
)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def read_json(path):
    return json.loads(path.read_text())

def packet_paths():
    return {p.relative_to(HERE).as_posix() for p in HERE.rglob('*')
            if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc'
            and p.name!='verification_manifest.json'}

def verify_file_rows(rows):
    for row in rows:
        path=HERE/row['path']
        data=path.read_bytes()
        assert len(data)==row['bytes'],row['path']
        assert digest(data)==row['sha256'],row['path']

def verify_original_inputs():
    manifest=read_json(HERE/'input_provenance.json')
    assert manifest['input_commit']==INPUT and manifest['input_tree']==TREE
    original_paths=set()
    blobs=set()
    for row in manifest['source_copies']:
        copy=(HERE/row['copy']).read_bytes()
        original=(REPOSITORY/row['repository_path']).read_bytes()
        assert copy==original,row['repository_path']
        assert len(copy)==row['bytes']
        assert digest(copy)==row['sha256']
        assert git_blob(copy)==row['git_blob']
        original_paths.add(row['repository_path'])
        blobs.add(row['git_blob'])
    for row in manifest['protected_original_files']:
        assert git_blob((REPOSITORY/row['path']).read_bytes())==row['git_blob'],row['path']
    assert len(manifest['source_copies'])==16
    return {'source_copies':16,'original_source_paths':len(original_paths),
            'unique_original_source_blobs':len(blobs),
            'protected_original_files':len(manifest['protected_original_files'])}

def verify_review_bindings():
    count=0
    for path in sorted((HERE/'reviews').glob('*.json')):
        record=read_json(path)
        bindings=record.get('bindings',record.get('reviewed_files',[]))
        if isinstance(bindings,dict):
            bindings=[{'path':p,'sha256':h} for p,h in bindings.items()]
        for row in bindings:
            assert '__pycache__' not in row['path'] and not row['path'].endswith('.pyc')
            assert digest((HERE/row['path']).read_bytes())==row['sha256'],(path.name,row['path'])
            count+=1
        if 'review_document_sha256' in record:
            assert digest(path.with_suffix('.md').read_bytes())==record['review_document_sha256']
        if 'tensor_sha256' in record:
            assert digest((HERE/'staple/complete_joint_staple_tensor.json').read_bytes())==record['tensor_sha256']
    return count

def verify_acceptance():
    decision=read_json(HERE/'acceptance/acceptance_decision.json')
    assert decision['input_commit']==INPUT
    assert decision['reviewed_score']=='1011/25'
    assert decision['new_completion_credit']==0
    assert decision['physical_current_margin_certified'] is False
    assert decision['physical_tuning_certified'] is False
    for row in decision['bindings']:
        path=(REPOSITORY/row['repository_path']) if 'repository_path' in row else (HERE/row['path'])
        assert digest(path.read_bytes())==row['sha256'],str(path)
    return len(decision['bindings'])

def run_program(relative):
    result=subprocess.run([sys.executable,'-I','-B',str(HERE/relative)],
                          cwd=REPOSITORY,text=True,capture_output=True,check=False)
    if result.returncode:
        raise RuntimeError(relative+' failed\n'+result.stdout+'\n'+result.stderr)
    parsed=json.loads(result.stdout)
    assert parsed.get('passed') is True or parsed.get('status')=='passed',relative
    return parsed

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',action='store_true')
    args=parser.parse_args()
    manifest=read_json(HERE/'verification_manifest.json')
    assert manifest['input_commit']==INPUT and manifest['input_tree']==TREE
    assert manifest['reviewed_score']=='1011/25' and manifest['new_completion_credit']==0
    rows=manifest['files']
    assert packet_paths()=={row['path'] for row in rows}
    verify_file_rows(rows)
    assert digest((REPOSITORY/WORKFLOW).read_bytes())==manifest['workflow_sha256']
    original=verify_original_inputs()
    review_count=verify_review_bindings()
    acceptance_count=verify_acceptance()
    staple=read_json(HERE/'staple/complete_joint_staple_certificate.json')
    current=read_json(HERE/'current/complete_marked_current_receipt.json')
    signed=read_json(HERE/'signed/electric_response_zero_exclusion_certificate.json')
    cutoff=read_json(HERE/'actual_cutoff_comparison_receipt.json')
    assert len(staple['primary_exact_groups'])==5
    assert current['primary_exact_method_groups']==3
    assert signed['scientific_method_groups_passed']==2
    assert cutoff['scientific_method_groups_passed']==1
    assert staple['complete_source_dimension']==1015 and staple['complete_square_tensor_slots']==6930
    assert staple['joint_star_radial_slots']==729
    assert staple['actual_current_margin_proved'] is False
    assert current['positive_current_relative_margin_proved'] is False
    assert signed['physical_signed_centers_evaluated']==0
    assert cutoff['current_normalization_comparison_proved'] is False
    primary=[]
    reviews=[]
    if args.replay:
        assert importlib.metadata.version('sympy')=='1.14.0'
        assert importlib.metadata.version('mpmath')=='1.3.0'
        for path,count in PRIMARY:
            run_program(path)
            primary.append({'program':path,'exact_method_groups':count,'passed':True})
        for path in REVIEW_PROGRAMS:
            run_program(path)
            reviews.append({'program':path,'additional_primary_groups':0,'passed':True})
        verify_file_rows(rows)
        assert packet_paths()=={row['path'] for row in rows}
    print(json.dumps({
        'status':'passed','input_commit':INPUT,'input_tree':TREE,
        'bound_packet_files':len(rows),'original_inputs':original,
        'independent_analytic_hash_bindings':review_count,
        'acceptance_hash_bindings':acceptance_count,
        'declared_primary_method_groups':11,
        'replayed_primary_method_groups':sum(row['exact_method_groups'] for row in primary),
        'primary_replays':primary,'independent_review_replays':reviews,
        'physical_current_margin_certified':False,'physical_tuning_certified':False,
        'reviewed_score':'1011/25','new_completion_credit':0,
    },indent=2,sort_keys=True))

if __name__=='__main__':
    main()
