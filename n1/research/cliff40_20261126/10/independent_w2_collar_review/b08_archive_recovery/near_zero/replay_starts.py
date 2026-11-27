import gzip,json,hashlib,zlib
from collections import Counter
from pathlib import Path
import numpy as np
from wilson_gauge import geometry,initial,sweep,curvature,mul
archive=Path("ward-a8-first.rows.gz").read_bytes()
raw=gzip.decompress(archive)
g=geometry(6); x0=np.flatnonzero(g[0][:,0]==0)
summary=Counter(); out=[]; batches=0
for line in raw.splitlines():
    p,c=line.rsplit(b" ",1); assert zlib.crc32(p)==int(c)
    r=json.loads(p)
    if r['kind']=='batch':
        batches+=1
        assert 'accepted' in r and type(r['accepted']) is int
        assert 'accepted_steps' not in r
        continue
    assert r['kind']=='start' and r['N']==6 and r['step']==0
    rng=np.random.default_rng(r['seed']); u=initial(6,rng,r['hot'])
    for _ in range(r['pure_sweeps']):sweep(u,g,r['beta'],rng)
    price=float(curvature(u,g)[1]/(6*len(u)))
    error=abs(price-r['base']['plaquette_price'])
    x=x0; a=np.zeros((len(x),4)); a[:,0]=1
    for _ in range(6):
        a=mul(a,u[x,0]);x=g[1][x,0]
    assert np.array_equal(x,x0)
    y=abs(a[:,0])/np.linalg.norm(a,axis=1)
    mos=float(np.min(y))
    passes=mos>=np.cos(11*np.pi/24)+1e-10
    out.append(dict(seed=r['seed'],beta=r['beta'],hot=r['hot'],step=0,price_error=error,base_mass=r['base']['m'],
                    min_abs_holonomy_scalar=mos,threshold_eligible_numerical=bool(passes),
                    field_sha256=hashlib.sha256(np.ascontiguousarray(u,dtype="<f8").tobytes()).hexdigest()))
    assert error<1e-10
    summary[(r['beta'],r['hot'],bool(passes))]+=1
    if len(out)%8==0:print("start fields",len(out),flush=True)
    if r["seed"] in (700000,700030):np.save(f"start-{r['seed']}.npy",u)
assert len(out)==64 and batches==1658
meta=dict(scope="Replayed initial fields before fermionic acceptance. Main trajectories have only batch acceptance totals, not ordered choices.",
          compressed_sha256=hashlib.sha256(archive).hexdigest(),batches_unrecovered=batches,
          summary=[dict(beta=k[0],hot=k[1],threshold_pass=k[2],n=cnt) for k,cnt in sorted(summary.items())],
          max_price_discrepancy=max(o['price_error'] for o in out),rows=out)
Path("near_zero_start_receipt.json").write_text(json.dumps(meta,indent=2)+"\n")
print({k:v for k,v in meta.items() if k!='rows'})
