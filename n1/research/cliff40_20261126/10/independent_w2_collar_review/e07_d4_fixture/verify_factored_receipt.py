import hashlib,json,re
from pathlib import Path
p=Path(__file__).resolve().parent
raw=(p/'factored_restart_receipt.json').read_bytes()
r=json.loads(raw)
canonical=lambda x:json.dumps(x,sort_keys=True,separators=(',',':')).encode()
sha=lambda x:hashlib.sha256(x).hexdigest()
assert sha(canonical(r['identity']))==r['run_key']
assert r['factorizations']==1 and r['hetrs_calls']==3 and r['factor_pivots_unchanged']
assert r['nrhs_fused']==48 and r['nrhs_groups']==[24,24]
groups=r['groups']
assert [x['origins'] for x in groups]==[[0,21],[36,111]]
assert [x['columns'] for x in groups]==[[0,24],[24,48]]
assert all(x['run_key']==r['run_key'] for x in groups)
for k in ('rhs_sha256','solution_sha256'):
    assert len({x[k] for x in groups})==2 and all(re.fullmatch('[0-9a-f]{64}',x[k]) for x in groups)
assert r['max_solution_diff']<2e-11 and r['max_marks_diff']<2e-11
assert max(r['residual_fused'],r['residual_separate'])<1e-8
assert not r['byte_equal_solution'] and not r['byte_equal_marks']
assert r['solution_fused_sha256']!=r['solution_separate_sha256'] and r['marks_fused_sha256']!=r['marks_separate_sha256']
# Bind exact partition to restart key, without claiming cross-width byte identity.
contract={'receipt_sha256':sha(raw),'parent_run_key':r['run_key'],'origins':r['identity']['origins'],
          'split_rhs_columns':[[0,24],[24,48]],'slices':groups,'solver_identity':r['identity']['solver'],
          'fused_width':48,'cross_layout_byte_merge':'REJECT','numeric_reconciliation':{'max_diff_abs_strict':'2e-11','source_residual_strict':'1e-8'},
          'scope':'fixed archived fixture inputs only; no cross-backend byte claim; factors not persisted'}
print(json.dumps({'partition_key':sha(canonical(contract)),'acceptance':contract},indent=2,sort_keys=True))

