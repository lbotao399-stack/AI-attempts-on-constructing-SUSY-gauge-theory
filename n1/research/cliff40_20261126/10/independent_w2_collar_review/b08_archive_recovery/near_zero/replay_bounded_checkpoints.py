import gzip,json,hashlib,zlib,time,copy,itertools
from collections import defaultdict
from pathlib import Path
import numpy as np
from wilson_gauge import geometry,initial,sweep,curvature
archive=Path("ward-a8-first.rows.gz").read_bytes()
assert hashlib.sha256(archive).hexdigest()=="d9eabbd0014c470155659e30e36ffc57965a48836cda7ce9549795441a8ae806"
by=defaultdict(list)
for line in gzip.decompress(archive).splitlines():
    a,b=line.rsplit(b" ",1); assert zlib.crc32(a)==int(b)
    r=json.loads(a);by[r["seed"]].append(r)
g=geometry(6)
p=lambda u:float(curvature(u,g)[1]/(6*len(u)))
d=lambda u:hashlib.sha256(np.ascontiguousarray(u,dtype="<f8").tobytes()).hexdigest()
def begin(r):
    rng=np.random.default_rng(r["seed"]);u=initial(6,rng,r["hot"])
    for _ in range(r["pure_sweeps"]):sweep(u,g,r["beta"],rng)
    assert abs(p(u)-r["base"]["plaquette_price"])<1e-12
    return u,rng
def apply(u,rng,r,rejs):
    for step in range(r["batch_size"]):
        t=u.copy();sweep(t,g,r["beta"],rng,r["fraction"]);rng.random()
        if step not in rejs:u=t
    return u
out=[]; total=0; clock=time.monotonic()
for seed,rows in sorted(by.items()):
    if len(rows)<2 or rows[1]["accepted"] not in (0,rows[1]["batch_size"]):continue
    u,rng=begin(rows[0])
    for r in rows[1:]:
        if r["accepted"] not in (0,r["batch_size"]):break
        u=apply(u,rng,r,set() if r["accepted"] else set(range(r["batch_size"])))
        assert abs(p(u)-r["base"]["plaquette_price"])<1e-12
        total+=r["batch_size"]
        out.append(dict(seed=seed,step=r["step"],all_accepted=bool(r["accepted"]),price_disp=abs(p(u)-r["base"]["plaquette_price"]),field_sha256=d(u)))
assert len(out)==17 and total==17*32
print("unambiguous prefix checkpoints",len(out),"on",len({k["seed"] for k in out}),"seeds",flush=True)
start,r=by[700002][:2]
assert r["step"]==32 and r["accepted"]==31
u,rng=begin(start)
state=copy.deepcopy(rng.bit_generator.state)
aim=r["base"]["plaquette_price"]; opts=[]
for i in range(32):
    assert time.monotonic()-clock<70,"timebox before full ambiguity enumeration"
    rg=np.random.default_rng(0);rg.bit_generator.state=copy.deepcopy(state)
    v=apply(u,rg,r,{i});opts.append((abs(p(v)-aim),i+1,d(v)))
    if opts[-1][0]<1e-12: np.save("checkpoint-700002-32.npy",v)
opt=sorted(opts)
assert opt[0][0]<1e-12 and opt[1][0]>1e-12
outmeta=dict(scope="Recorded decisions logically forced by counts in leading blocks; one ambiguous 31/32 block completely enumerated, numerical price used to identify unique candidate. No comparison against original raw field hash or independent accept dynamics.",
             leading_checkpoints=out,leading_transitions=total,
             ambiguity=dict(seed=700002,step=32,possibilities=len(opt),best_price_discrepancy=opt[0][0],
                            selected_rejection_step=opt[0][1],field_sha=opt[0][2],second_best_price_discrepancy=opt[1][0],all_candidates=opt))
Path("bounded_checkpoint_receipt.json").write_text(json.dumps(outmeta,indent=2)+"\n")
print({k:v for k,v in outmeta["ambiguity"].items() if k!="all_candidates"})
