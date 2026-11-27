import gzip,json,hashlib,math,zlib
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from wilson_gauge import geometry,initial,sweep,curvature
from ward_sample import measure
seed=700050; g=geometry(6); starts=[]
for line in gzip.decompress(Path("ward-a8-first.rows.gz").read_bytes()).splitlines():
    raw,crc=line.rsplit(b" ",1); assert zlib.crc32(raw)==int(crc)
    r=json.loads(raw)
    if r["kind"]=="start" and r["seed"]==seed:starts.append(r)
assert len(starts)==1
r=starts[0]; rng=np.random.default_rng(seed); u=initial(6,rng,r["hot"])
for _ in range(r["pure_sweeps"]):sweep(u,g,r["beta"],rng)
sha=hashlib.sha256(np.ascontiguousarray(u,dtype="<f8").tobytes()).hexdigest()
assert sha == "f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d"
# Treat finite binary64 inputs as exact dyadics, then normalize each link.
def mul(a,b):
 a0,a1,a2,a3=a;b0,b1,b2,b3=b
 return (a0*b0-a1*b1-a2*b2-a3*b3,a0*b1+a1*b0+a2*b3-a3*b2,
         a0*b2-a1*b3+a2*b0+a3*b1,a0*b3+a1*b2-a2*b1+a3*b0)
angles2=[]
for x in np.flatnonzero(g[0][:,0]==0):
    a=(F(1),F(0),F(0),F(0))
    for j in range(6):
        a=mul(a,tuple(F(float(q)) for q in u[x,0]))
        x=g[1][x,0]
    angles2.append(a[0]**2/sum(t*t for t in a))
assert len(angles2)==216 and min(angles2)>F(1,36) # sin(pi/24)<pi/24<1/6.
print("exact normalized min holonomy scalar squared",float(min(angles2)),flush=True)
np.save("start-700050.npy",u)
marks=[]
for m in (F(-1,2592),F(-1,5184),F(0)):
    o=measure(u,g,float(m),tuple(r.get("source_sites",[0])))
    assert o["sign"]==1
    c,t,s=o["channels"][2]; D=c[0]*t[1]-c[1]*t[0]; N=s[1]*t[0]-s[0]*t[1]
    q=dict(m=str(m),sign=o["sign"],source_residual=o["source_residual"],D_single_field=D,N_single_field=N,
           log_abs_pf=o["log_abs_pf"])
    if m==-F(1,5184):
        err=max(abs(o["log_abs_pf"]-r["base"]["log_abs_pf"]),float(np.max(abs(np.array(o["channels"])-r["base"]["channels"]))))
        assert err<1e-7
        q["archive_center_max_error"]=err
    marks.append(q);print(q,flush=True)
meta=dict(seed=seed,field_sha256=sha,normalized_holonomy_min_squared=str(min(angles2)),sufficient_rational_threshold_squared="1/36",masses=marks,
          scope="Single reconstructed initialization, not stabilized signed Wilson distribution. Exact holonomy test is on normalized dyadic input; measured native marks are binary64.")
Path("positive_start_receipt.json").write_text(json.dumps(meta,indent=2)+"\n")
