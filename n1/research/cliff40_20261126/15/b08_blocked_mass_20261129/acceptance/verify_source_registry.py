from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent
registry = json.loads((root / 'source_registry.json').read_text())
assert registry['input_commit'] == '066aca08ef3b653ea76d64cfd999979e05a1c9ae'
assert registry['input_tree'] == '28cc97804f53363e8c81a2e6c402207dab123afe'
assert registry['unchanged_ledger_git_blob'] == '907edb7ca9bf348b5ca547bb87503470527a657d'
assert registry['unchanged_assessment_git_blob'] == '378c320d152b09b8a3c6e5e20277fe6c76e2510b'
assert len(registry['sources']) == 10
for source in registry['sources']:
    data = (root / source['local_path']).read_bytes()
    git_blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    assert git_blob == source['git_blob'], source['local_path']
    assert len(data) == source['bytes'], source['local_path']
    assert hashlib.sha256(data).hexdigest() == source['sha256'], source['local_path']
print(json.dumps({'verified_exact_source_blobs': len(registry['sources']),
                  'source_checks_are_scientific_groups': False,
                  'full_ledger_redownloaded': False}, indent=2))
