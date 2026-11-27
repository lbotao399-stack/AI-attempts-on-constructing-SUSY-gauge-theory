import gzip,json,hashlib,zlib
from pathlib import Path
import numpy as np
from wilson_gauge import geometry
from ward_sample import measure
rows=[]
for line in gzip.decompress(Path("ward-a8-first.rows.gz").read_bytes()).splitlines():
 raw,crc=line.rsplit(b" ",1);assert zlib.crc32(raw)==int(crc)
 r=json.loads(raw)
 if (r["seed"],r["step"])==(700002,32):rows.append(r)
assert len(rows)==1
r=rows[0];u=np.load("checkpoint-700002-32.npy",allow_pickle=False)
assert hashlib.sha256(np.ascontiguousarray(u,dtype="<f8").tobytes()).hexdigest()=="9daf58c787b731fc1337d69ba4016f64331a8c6b0282ebf2c66a15bbd848b42b"
g=geometry(6); out=[]
for exact in [r["base"],*r["endpoints"]]:
 o=measure(u,g,exact["m"],tuple(r.get("source_sites",[0])))
 e=float(np.max(abs(np.asarray(o["channels"])-exact["channels"])))
 lf=abs(o["log_abs_pf"]-exact["log_abs_pf"])
 q=dict(m=o["m"],actual_sign=o["sign"],same_sign=o["sign"]==exact["sign"],max_mark_discrepancy=e,logpf_discrepancy=lf)
 assert q["same_sign"] and e<1e-8 and lf<1e-7
 out.append(q);print(q,flush=True)
Path("checkpoint_native_marks.json").write_text(json.dumps(out,indent=2)+"\n")
