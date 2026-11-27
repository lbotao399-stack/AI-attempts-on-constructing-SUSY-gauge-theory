import gzip,hashlib,json,zlib
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
import numpy as np
from wilson_gauge import geometry
from bounded_ward import observation
g=geometry(6)
archive={}
by=defaultdict(lambda:[F(0),F(0),0,0])
for j in gzip.decompress(Path("bounded-first294.rows.gz").read_bytes()).splitlines():
 a,b=j.rsplit(b' ',1);assert zlib.crc32(a)==int(b)
 r=json.loads(a); archive[r["seed"],r["step"]]=r
meta=json.loads(Path("replay_retained_receipt.json").read_text())
for t in meta["rows"]:
 r=archive[t["seed"],t["step"]]
 for m,w in zip(r["masses"],r["signed_weight"]):
  k=(m,r["seed"])
  by[k][0]+=abs(F(w))
  by[k][2]+=1
  if t["all_lines_pass_geometry"]:
   by[k][1]+=abs(F(w));by[k][3]+=1
for (m,s),(a,b,n,q) in sorted(by.items()):
 print("finite archive",m,s,n,q,"fraction",float(b/a) if a else None,flush=True)
res=[]
for seed,step in ((819000,0),(819003,294)):
 u=np.load(f"field-{seed}-{step}.npy")
 r=archive[seed,step];ms=tuple(F(m) for m in r["masses"])
 current=observation(u,g,ms,tuple(r["source_sites"]))
 w,channels=current[1][:,0],current[1][:,1:].reshape(3,3,3,2)
 d=max(float(np.max(np.abs(w-r["signed_weight"]))),float(np.max(np.abs(channels-r["signed_channels"]))))
 row=dict(seed=seed,step=step,abs_max_weight_channel_discrepancy=d,log_envelope_delta=current[0]-r["log_envelope"])
 print(row,flush=True);res.append(row)
 assert d<1e-8 and abs(row["log_envelope_delta"])<1e-7
Path("native_marks.json").write_text(json.dumps(res,indent=2)+"\n")
