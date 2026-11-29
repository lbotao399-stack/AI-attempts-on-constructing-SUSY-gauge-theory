#!/usr/bin/env python3
"""Verify frozen provenance and replay the declared structured-Haar checks."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
INPUT = '0325a3c896573496f97788d120467392999c42d0'
TREE = '7316761eaf74b0723634029ecf7c207e1050cf95'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def verify_bytes(manifest):
    assert manifest['input_commit']==INPUT and manifest['input_tree']==TREE
    assert manifest['scientific_method_groups']==17
    assert manifest['reviewed_score']=='1011/25'
    assert manifest['completion_credit_claimed']=='0'
    expected = {row['path'] for row in manifest['files']}
    actual = {file.relative_to(ROOT).as_posix() for file in ROOT.rglob('*')
              if file.is_file() and '__pycache__' not in file.parts
              and file.name!='verification_manifest.json'}
    assert expected==actual, {'unbound':sorted(actual-expected),'missing':sorted(expected-actual)}
    for row in manifest['files']:
        data = (ROOT/row['path']).read_bytes()
        assert len(data)==row['bytes'], row['path']
        assert digest(data)==row['sha256'] and git_blob(data)==row['git_blob'], row['path']
    acceptance = json.loads((ROOT/'acceptance/acceptance_decision.json').read_text())
    for row in acceptance['reviewed_files']:
        assert digest((ROOT/row['path']).read_bytes())==row['sha256'], row['path']
    for row in manifest['analytic_review_bindings']:
        assert row['sha256'] in (ROOT/row['review_file']).read_text(), row['review_file']
        assert digest((ROOT/row['reviewed_file']).read_bytes())==row['sha256'], row['reviewed_file']
    provenance = json.loads((ROOT/'input_provenance.json').read_text())
    assert provenance['input_commit']==INPUT and provenance['input_tree']==TREE
    for row in provenance['sources']:
        data = (ROOT/row['local_path']).read_bytes()
        assert digest(data)==row['sha256'] and git_blob(data)==row['git_blob'], row['local_path']
    checked_originals = 0
    for ancestor in ROOT.parents:
        if (ancestor/'n1/research/cliff40_20261126/15').is_dir():
            for row in provenance['sources']:
                data = (ancestor/row['repository_path']).read_bytes()
                assert digest(data)==row['sha256'] and git_blob(data)==row['git_blob'], row['repository_path']
                checked_originals += 1
            break
    return {'bound_packet_files':len(expected),
            'acceptance_hash_bindings':len(acceptance['reviewed_files']),
            'distinct_analytic_review_bindings':len(manifest['analytic_review_bindings']),
            'bound_original_input_copies':len(provenance['sources']),
            'original_repository_files_checked':checked_originals}


def replay(specification):
    process = subprocess.run([sys.executable,'-I','-B',str(ROOT/specification['script'])],
                             cwd=ROOT,text=True,stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE,check=False)
    if process.returncode:
        raise AssertionError({'script':specification['script'],
                              'stdout_tail':process.stdout[-4000:],
                              'stderr_tail':process.stderr[-4000:]})
    result = json.loads(process.stdout)
    assert result[specification['count_key']]==specification['groups']
    certificate = json.loads((ROOT/specification['certificate']).read_text())
    assert certificate[specification.get('certificate_count_key',specification['count_key'])]==specification['groups']
    if specification.get('stdout_is_full_certificate',True):
        assert result==certificate, specification['script']
    return {'script':specification['script'],'groups_passed':specification['groups']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',action='store_true')
    args = parser.parse_args()
    manifest = json.loads((ROOT/'verification_manifest.json').read_text())
    result = {'status':'passed','input_commit':INPUT,
              'provenance_groups_passed':2,'provenance':verify_bytes(manifest),
              'original_physical_signed_centers_evaluated':0,
              'all_period_paired_Haar_off_diagonal':'0',
              'tuned_family_constructed':False,
              'completion_credit':'0','reviewed_score':'1011/25'}
    if args.replay:
        with ThreadPoolExecutor(max_workers=2) as executor:
            result['scientific_replays']=list(executor.map(replay,manifest['replays']))
        result['scientific_method_groups_passed']=sum(item['groups_passed'] for item in result['scientific_replays'])
        assert result['scientific_method_groups_passed']==17
        assert result['provenance']==verify_bytes(manifest), 'a read-only replay changed frozen files'
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
