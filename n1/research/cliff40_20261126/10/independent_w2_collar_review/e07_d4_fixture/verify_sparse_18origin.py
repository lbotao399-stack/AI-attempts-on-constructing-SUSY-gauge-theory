import hashlib,json
from pathlib import Path
p=Path(__file__).resolve().parent
raw=(p/'sparse_18origin_receipt.json').read_bytes()
r=json.loads(raw)
sha=lambda x:hashlib.sha256(x).hexdigest()
dump=lambda x:json.dumps(x,sort_keys=True,separators=(',',':')).encode()
k=r['identity']; parts=k['partition']
assert len(parts)==12 and all(len(x)==18 for x in parts)
assert [u for q in parts for u in q]==list(range(216))
assert sha((p/'sparse_18origin_fixture.py').read_bytes())==k['source_sha256']
assert sha((p/'e07_d4_fixture.py').read_bytes())==k['ref_sha256']
assert [sha((p/f).read_bytes()) for f in ('ward_sample.py','wilson_gauge.py','hermitian.py')]==k['pins']
assert r['partition_key']==sha(dump(k))
assert r['origins']==parts[r['batch']]==[x['origin'] for x in r['rows']]
assert r['rhs_columns']==216 and r['resource']['rhs_bytes']==26873856
assert r['batch_key']==sha(dump([r['partition_key'],r['batch'],r['origins'],r['rhs_sha256']]))
assert all(sha(dump(row['marks']))==row['marks_sha256'] and row['residual']<1e-8 for row in r['rows'])
assert r['pf_sign'] in (1,-1) and r['factor_in_place'] and r['rhs_in_place']
print('PASS partition and batch hashes, exact 18 ordered marks and resource fields',r['partition_key'],r['batch_key'])

