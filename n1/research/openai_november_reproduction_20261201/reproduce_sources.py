"""Pin and replay the source-level manifest checks; this never asserts a theorem build."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

PINS = {
    'OpenAI-YM-20261104': 'c1bb5a5566b2bad9d593980d470439f815895317',
    'OpenAI-QCD-20261104': '53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7',
    'OpenAI-chiral-20261115': '986dd35e0c0c930b90b0cd5886fb066ff7126be0',
    'OpenAI-informal-20261115': '6ca21d98b4022263fd7f2a3de5b5913b8495ee02',
    'chiral': 'd90e1031fbd7cd06372bf359678e60bb92065533',
}
Y, Q, C, M, R = PINS
THMS = [
    (Y, 'lean/ComparatorChallenges/Existence.json', 'YangMills.jointExistence'),
    (Y, 'lean/ComparatorChallenges/Matching.json', 'YangMills.perturbativeMatching'),
    (Q, 'comparator/frozen/comparator.json', 'YM.Massive.interacting_six'),
    (C, 'comparator.json', 'ChiralSU5.exists_interacting_three_generation_theory_with_exact_running'),
]

def capture(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True, stderr=subprocess.STDOUT)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('sources', type=Path, help='directory holding exact pinned clones')
    args = p.parse_args()
    root = args.sources.resolve()
    repo_receipts = {}
    for repo, expected in PINS.items():
        base = root / repo
        found = capture(['git', 'rev-parse', 'HEAD'], base).strip()
        if found != expected or capture(['git', 'status', '--porcelain', '--untracked-files=no'], base).strip():
            raise ValueError(f'{repo}: mismatch or modified tracked source')
        repo_receipts[repo] = {'HEAD': found}
    for repo, name, size in ((Y,'SOURCES.sha256',37673),(C,'SHA256SUMS',16543),(M,'SHA256SUMS',1)):
        base = root / repo
        lines = capture(['sha256sum','--check','--strict',name], base).splitlines()
        assert len(lines)==size and all(line.endswith(': OK') for line in lines)
        repo_receipts[repo]['source_manifest_entries_checked'] = len(lines)
        repo_receipts[repo]['source_manifest_sha256'] = hashlib.sha256((base/name).read_bytes()).hexdigest()
    base = root / Q
    qc = capture(['python3','-I','-B','comparator/check-inputs'],base).splitlines()
    assert qc[0] == 'Verified 222 frozen inputs and 7597 submission inputs.'
    repo_receipts[Q]['official_input_check'] = qc
    pdf = root / M / 'continuum-yang-mills-theory.pdf'
    assert pdf.stat().st_size == 9137044
    assert hashlib.sha256(pdf.read_bytes()).hexdigest()=='1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24'
    pdf_info = capture(['pdfinfo','continuum-yang-mills-theory.pdf'], root/M)
    assert any(row.split()==['Pages:','1147'] for row in pdf_info.splitlines())
    results = {}
    for repo, file, theorem in THMS:
        config = json.loads((root/repo/file).read_text())
        assert config['theorem_names']==[theorem]
        assert set(config['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
        assert config['challenge_module']!=config['solution_module']
        results[theorem] = {k:config[k] for k in ('challenge_module','solution_module','permitted_axioms')}
    # An upstream record, not a local proof run.
    chiral_upstream = json.loads((root/C/'verification/acceptance.json').read_text())
    assert chiral_upstream['native_comparator_exit']==0
    logs = (root/C/'verification/comparison.log').read_text()
    assert all(s in logs for s in ('con-ron kernel accepts the solution','Lean default kernel accepts the solution'))
    print(json.dumps({'scope':'source level only; no local final theorem check',
          'sources':repo_receipts,'theorem_contracts':results,'manuscript_pages':1147,
          'chiral_upstream_acceptance_record_retained':True},indent=2,sort_keys=True))

if __name__=='__main__':
    main()
