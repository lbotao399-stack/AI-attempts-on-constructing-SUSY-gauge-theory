import hashlib,json,statistics,math
from pathlib import Path
d=Path(__file__).resolve().parent
rd=lambda x:(d/x).read_bytes()
r=json.loads(rd('fused_216origin_receipt.json'))
def c(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
def h(x):return hashlib.sha256(x).hexdigest()
i=r['identity']; P=r['partition_key']
assert P==h(c(i))
assert i['source_sha256']==h(rd('fused_216origin_fixture.py'))
assert i['sparse_source_sha256']==h(rd('sparse_18origin_fixture.py'))
assert i['parent_fixture_sha256']==h(rd('e07_d4_fixture.py'))
assert all(int(x)<=2 for x in i['thread_caps'].values())
assert r['factorizations']==1 and r['hetrs_calls']==12 and not r['factor_persisted']
assert r['number_unique_marks']==216 and r['total_solved_rhs']==2592 and r['nrhs_resident']==216
B=r['batches']; rows=[]
assert len(B)==12 and len({b['rhs_sha256'] for b in B})==12
for j,b in enumerate(B):
    assert b['batch']==j and b['rhs_columns']==216
    assert b['origins']==i['partition'][j]==list(range(18*j,18*(j+1)))
    assert b['batch_key']==h(c([P,j,b['origins'],b['rhs_sha256']]))
    assert [x['origin'] for x in b['rows']]==b['origins']
    assert all(h(c(x['marks']))==x['marks_sha256'] for x in b['rows'])
    for x in b['rows']:
        J,D=x['marks']['J'],x['marks']['D4']
        assert len(J)==2 and all(len(t)==3 and all(len(z)==2 for z in t) for t in J)
        assert len(D)==3 and all(len(z)==2 for z in D)
        assert all(math.isclose(D[q][k],-(J[1][q][k]-J[0][q][k])/2,abs_tol=1e-13)
                   for q in range(3) for k in range(2))
        assert all(math.isclose(z[2][k],z[0][k]+z[1][k],abs_tol=1e-12)
                   for z in [*J,D] for k in range(2))
    rows+=b['rows']
assert len(rows)==216 and [q['origin'] for q in rows]==list(range(216))
assert max(q['residual'] for q in rows)==r['max_residual']<1e-8
assert r['peak_rss_bytes']<r['rss_stop_threshold_bytes']
assert r['prior_batch0_max_mark_diff']<2e-11
print('PASS 216 unique origins, 12 ordered RHS/source hashes, one factor and RSS guard')
print('receipt_sha256',h(rd('fused_216origin_receipt.json')),'partition_key',P)
print('elapsed_seconds',r['elapsed_seconds'],'peak_rss_bytes',r['peak_rss_bytes'],'max_residual',r['max_residual'])
print('batch seconds min median max',min(b['elapsed_seconds'] for b in B),statistics.median(b['elapsed_seconds'] for b in B),max(b['elapsed_seconds'] for b in B))

