"""Wall-slot proxy from pinned original matched rows, not live timing or authorization."""
import argparse,hashlib,json,gzip,zlib
from decimal import Decimal as Q
from statistics import median
from collections import defaultdict
from pathlib import Path

PIN="022f2d3b67d24305f4e997787d1d562782e800c046acc57e4837ca64a23ce809"
p=argparse.ArgumentParser();p.add_argument("archived_gzip",type=Path);a=p.parse_args()
b=a.archived_gzip.read_bytes();assert hashlib.sha256(b).hexdigest()==PIN
out=defaultdict(dict)
for l in gzip.decompress(b).splitlines():
    buf,crc=l.rsplit(b" ",1);assert zlib.crc32(buf)==int(crc)
    r=json.loads(buf,parse_float=Q)
    if r["seed"]%16 not in (2,3) or r["step"] not in (2048,4096):continue
    assert r["beta"]==8 and r["N"]==6 and r["t"]==2
    assert r["source_sites"]==[0,21,111,126] and r["base"]["m"]==Q("-0.00019290123456790122")
    assert r["step"] not in out[r["seed"]]
    out[r["seed"]][r["step"]]=r["wall_seconds"]
assert len(out)==8 and all(set(r)=={2048,4096} for r in out.values())
s=[(r[4096]-r[2048])/2048 for r in out.values()]
assert min(s)>0
hrs=[24*4352*k/3600 for k in (min(s),median(s),max(s))]
print(json.dumps({"original_matched_seed_count":8,"late_window":[2048,4096],
                  "seconds_per_historical_step":{"min":str(min(s)),"median":str(median(s)),"max":str(max(s))},
                  "future_plan_target_proposals":24*4352,
                  "mechanical_slot_hour_proxy_min_median_max":[str(x) for x in hrs],
                  "scope":"Historical old-base durations including its evaluation protocol; no hardware equivalence or current throughput claimed."},indent=2))
