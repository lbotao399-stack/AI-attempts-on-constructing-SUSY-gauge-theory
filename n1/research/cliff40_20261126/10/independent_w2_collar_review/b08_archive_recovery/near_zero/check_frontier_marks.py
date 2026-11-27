import gzip,json,hashlib,zlib
from pathlib import Path
import numpy as np
from wilson_gauge import geometry
from ward_sample import measure
wanted={(700001,32),(700002,64)}; rows={}
for line in gzip.decompress(Path('ward-a8-first.rows.gz').read_bytes()).splitlines():
 b,c=line.rsplit(b' ',1);assert zlib.crc32(b)==int(c)
 r=json.loads(b); key=r["seed"],r["step"]
 if key in wanted:rows[key]=r
frontier={ (r['seed'],r['step']):r for r in json.loads(Path('one_reject_frontier_receipt.json').read_text())}
assert set(rows)==wanted
g=geometry(6); out=[]
for (seed,step),r in sorted(rows.items()):
 u=np.load(f'frontier-{seed}-{step}.npy',allow_pickle=False)
 expected=frontier[seed,step]['best'][2]
 assert hashlib.sha256(np.ascontiguousarray(u,dtype="<f8").tobytes()).hexdigest()==expected
 for a in [r["base"],*r["endpoints"]]:
  b=measure(u,g,a["m"],tuple(r.get("source_sites",[0])))
  e=float(np.max(abs(np.asarray(b["channels"])-a["channels"])))
  q=dict(seed=seed,step=step,beta=r["beta"],m=a["m"],sign_match=b["sign"]==a["sign"],marks_max_error=e,logpf_abs_error=abs(b["log_abs_pf"]-a["log_abs_pf"]))
  assert q["sign_match"] and e<1e-8 and q["logpf_abs_error"]<1e-7
  out.append(q);print(q,flush=True)
Path('frontier_native_marks.json').write_text(json.dumps(out,indent=2)+"\n")
