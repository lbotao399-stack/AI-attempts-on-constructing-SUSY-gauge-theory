import sys,json,gzip,zlib
from collections import defaultdict
from decimal import Decimal
from pathlib import Path
from abs0 import PIN,blob,sha
p=Path(sys.argv[1]); compressed=p.read_bytes(); assert blob(compressed)==PIN
by_seed=defaultdict(list)
for row in gzip.decompress(compressed).splitlines():
 raw,crc=row.rsplit(b" ",1); assert crc==str(zlib.crc32(raw)).encode()
 r=json.loads(raw,parse_float=Decimal); by_seed[r["seed"]].append(r)
groups=defaultdict(list)
for seed,rr in sorted(by_seed.items()):
 assert len(rr)==129 and [r["step"] for r in rr]==list(range(0,4097,32))
 disposition=set()
 for r in rr:
  assert r["N"]==6 and r["t"]==2 and r["source_sites"]==[0,21,111,126] and r["hot"]==bool(seed%2) and r["pure_sweeps"]==256
  if r["step"]:
   assert r["batch_size"]==32 and r["fraction"]==Decimal("0.5") and (0 in [x["m"] for x in r["endpoints"]]) == (r["base"]["m"]==Decimal("-0.00019290123456790122"))
  disposition.add((r["beta"],str(r["base"]["m"])))
 assert len(disposition)==1; groups[disposition.pop()].append(seed)
r=[]
for (beta,m),seeds in sorted(groups.items()):
 selected=beta==8 and m=="-0.00019290123456790122"
 r.append(dict(beta=beta,m_base=m,selected=selected,seeds=seeds,
    reason="exact protocol" if selected else "different beta" if beta!=8 and m=="-0.00019290123456790122" else "different base mass and no cap target" if beta==8 else "different beta and base mass; no cap target"))
assert sum(len(x["seeds"]) for x in r)==64 and sum(len(x["seeds"]) for x in r if x["selected"])==8
print(json.dumps(dict(blob=PIN,sha256=sha(compressed),groups=r),sort_keys=True,indent=2))
