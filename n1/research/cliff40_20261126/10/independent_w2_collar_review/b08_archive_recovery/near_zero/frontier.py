import json,gzip,zlib,hashlib,sys
from pathlib import Path
from collections import defaultdict,Counter
from math import comb
p=Path(sys.argv[1]); a=(p/'ward-a8-first.rows.gz').read_bytes()
assert hashlib.sha256(a).hexdigest()=="d9eabbd0014c470155659e30e36ffc57965a48836cda7ce9549795441a8ae806"
r=defaultdict(list)
for ln in gzip.decompress(a).splitlines():
 x,c=ln.rsplit(b" ",1); assert zlib.crc32(x)==int(c)
 row=json.loads(x); r[row["seed"]].append(row)
receipts=json.loads((p/'bounded_checkpoint_receipt.json').read_text())
cursor={s:0 for s in r}
for v in receipts['leading_checkpoints']+[receipts['ambiguity']]:
 cursor[v['seed']]=max(cursor[v['seed']],v['step'])
hist=Counter()
for s,lst in r.items():
 assert lst[0]['step']==0
 for j,v in enumerate(lst[1:],1):
  assert v['step']==32*j and v['batch_size']==32 and 0<=v['accepted']<=32
  hist[min(v['accepted'],32-v['accepted'])]+=1
def tasks(cursor):
 for s,lst in sorted(r.items()):
  i=cursor[s]//32+1
  if i<len(lst):
   row=lst[i]; yield s,row['step'],row['accepted']
front=sorted((comb(32,k),s,t,k) for s,t,k in tasks(cursor))
for cap in (1,32,496,4960):
 included=[x for x in front if x[0]<=cap]
 print(cap,len(included),sum(x[0] for x in included),included if cap<=32 else "")
print("full histogram by min(a,r)", sorted(hist.items()))
print("total",sum(hist.values()))
print("smallest planned frontier first 16",front[:16])

