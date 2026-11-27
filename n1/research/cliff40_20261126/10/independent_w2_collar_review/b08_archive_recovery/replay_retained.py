import gzip,hashlib,json,zlib
from collections import defaultdict
from pathlib import Path
from fractions import Fraction
import numpy as np
from wilson_gauge import geometry,initial,sweep,curvature,mul
p=Path("bounded-first294.rows.gz")
raw=gzip.decompress(p.read_bytes())
assert hashlib.sha256(raw).hexdigest()=="1a206b7050da79d3410791aa82dc4e93304eead3d65b5663985f7a03c8303ff6"
groups=defaultdict(list)
for l in raw.splitlines():
    a,b=l.rsplit(b" ",1); assert zlib.crc32(a)==int(b)
    r=json.loads(a); groups[r["seed"]].append(r)
assert len(groups)==4 and sum(map(len,groups.values()))==1180
g=geometry(6)
start=np.flatnonzero(g[0][:,0]==0)
def geo(u):
    x=start
    w=np.zeros((len(x),4)); w[:,0]=1
    for _ in range(6):
        w=mul(w,u[x,0]); x=g[1][x,0]
    assert np.array_equal(x,start)
    w/=np.linalg.norm(w,axis=1,keepdims=True)
    absmin=float(np.min(np.abs(w[:,0])))
    return absmin, int(np.count_nonzero(np.abs(w[:,0])>=np.cos(11*np.pi/24)))
hist=[]; ma=0.; failures=[]; th=np.cos(11*np.pi/24)
for seed,rows in sorted(groups.items()):
    meta=rows[0]; assert [r["step"] for r in rows]==list(range(295))
    assert all((r["beta"],r["masses"],r["fraction"],r["haar_probability"],r["pure_sweeps"])==(meta["beta"],meta["masses"],meta["fraction"],meta["haar_probability"],meta["pure_sweeps"]) for r in rows)
    rng=np.random.default_rng(seed)
    u=initial(6,rng,hot=bool(seed%2))
    for _ in range(meta["pure_sweeps"]): sweep(u,g,meta["beta"],rng)
    for j,r in enumerate(rows):
        if j:
            haar=rng.random()<meta["haar_probability"]
            if ('haar' if haar else 'wilson')!=r["proposal"]:
                raise ValueError(("proposal stream diverged",seed,j))
            if haar: v=initial(6,rng,hot=True)
            else:
                v=u.copy(); sweep(v,g,meta["beta"],rng,fraction=meta["fraction"])
            rng.random() # consume the original acceptance draw; replay recorded decision.
            if r["accepted"]: u=v
        else: assert r["proposal"]=="initial" and r["accepted"]
        _,price=curvature(u,g)
        err=abs(float(price)-r["wilson_price"]); ma=max(ma,err)
        if err>1e-7: failures.append([seed,j,err])
        amin,n=geo(u)
        eligible=n==len(start) and abs(amin-th)>1e-10
        # Only a geometric classification. The archived mass values are not in
        # the m>=-1/2592 Pf-affine orientation certificate.
        assert all(Fraction(m)<Fraction(-1,2592) for m in r["masses"])
        hist.append(dict(seed=seed,step=j,accepted=r["accepted"],proposal=r["proposal"],price_error=err,absmin_temporal_scalar=amin,
                   lines_above_small_angle_threshold=n,all_lines_pass_geometry=bool(eligible),field_sha256=hashlib.sha256(np.ascontiguousarray(u,dtype="<f8").tobytes()).hexdigest()))
        if j in (0,294): np.save("field-"+str(seed)+"-"+str(j)+".npy",u)
    print(seed,"replayed",len(rows),flush=True)
out=dict(scope="Recorded-decision numerical replay; no original field identity hash or stochastic coverage claim; heavy archive masses outside orientation lemma.",
         archive_comparison_max_wilson_price_error=ma,price_failures=failures,numerically_matched=len(hist)-len(failures),rows=hist,
         all_lines_pass_geometric_class=sum(x["all_lines_pass_geometry"] for x in hist))
Path("replay_retained_receipt.json").write_text(json.dumps(out,indent=2)+"\n")
print({k:v for k,v in out.items() if k!="rows"})
if failures: raise SystemExit(2)
