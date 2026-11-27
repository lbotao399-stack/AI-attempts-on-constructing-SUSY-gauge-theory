"""Recorded-price numerical reconstruction, not MCMC or a recovered hash."""
import copy,gzip,hashlib,json,time,zlib
from collections import defaultdict
from pathlib import Path
import numpy as np
from wilson_gauge import geometry,initial,sweep,curvature
BASE=Path("."); anchor=json.loads((BASE/"bounded_checkpoint_receipt.json").read_text())
archive=(BASE/"ward-a8-first.rows.gz").read_bytes()
assert hashlib.sha256(archive).hexdigest()=="d9eabbd0014c470155659e30e36ffc57965a48836cda7ce9549795441a8ae806"
g=geometry(6); by=defaultdict(list)
for line in gzip.decompress(archive).splitlines():
    x,y=line.rsplit(b" ",1); assert zlib.crc32(x)==int(y)
    r=json.loads(x);by[r["seed"]].append(r)
cursor={s:0 for s in by}
base_reject=anchor["ambiguity"]["selected_rejection_step"]
assert type(base_reject) is int and 1<=base_reject<=32
for x in anchor["leading_checkpoints"]+[anchor["ambiguity"]]:
    cursor[x["seed"]]=max(cursor[x["seed"]],x["step"])
targets=[(s,rows[cursor[s]//32+1]) for s,rows in sorted(by.items()) if cursor[s]//32+1<len(rows) and rows[cursor[s]//32+1]["accepted"]==31]
assert len(targets)==27
price=lambda u:float(curvature(u,g)[1]/(6*len(u)))
digest=lambda u:hashlib.sha256(np.ascontiguousarray(u,dtype="<f8").tobytes()).hexdigest()
eps=1e-12
def candidate(u,rng,r):
    v=u.copy(); sweep(v,g,r["beta"],rng,r["fraction"]);rng.random()
    return v
def initial_and_prefix(s):
    r=by[s][0];rng=np.random.default_rng(s);u=initial(6,rng,r["hot"])
    for _ in range(r["pure_sweeps"]):sweep(u,g,r["beta"],rng)
    assert abs(price(u)-r["base"]["plaquette_price"])<eps
    for r in by[s][1:cursor[s]//32+1]:
        assert r["accepted"] in (0,32) or (s,r["step"],r["accepted"])==(700002,32,31)
        for j in range(1,33):
            v=candidate(u,rng,r)
            if r["accepted"] and not (r["accepted"]==31 and j==base_reject):
                u=v
        assert abs(price(u)-r["base"]["plaquette_price"])<eps
    return u,rng
start=time.monotonic(); out=[]
for s,r in targets:
    if time.monotonic()-start>115:break
    u,rng=initial_and_prefix(s)
    stages=[]; tape=[]
    v=u
    for j in range(32):
        tape.append(copy.deepcopy(rng.bit_generator.state))
        stages.append(v)
        v=candidate(v,rng,r)
    opts=[]; chosen={}
    # Carry the common all-accept prefix just before the one skipped proposal.
    for j in range(32):
        v=stages[j]
        if j+1<32:
            rg=np.random.default_rng(0);rg.bit_generator.state=copy.deepcopy(tape[j+1])
            for k in range(j+1,32):v=candidate(v,rg,r)
            assert rg.bit_generator.state==rng.bit_generator.state
        err=abs(price(v)-r["base"]["plaquette_price"]); sha=digest(v); opts.append((err,j+1,sha))
        if err<eps: chosen[j+1]=v
    order=sorted(opts)
    result=dict(seed=s,step=r["step"],hypotheses=32,proposal_sweeps=32+(31*32)//2,
                selected_rejections=sorted(chosen),best=order[0],second=order[1],
                status="UNIQUE_NUMERICAL" if len(chosen)==1 else "UNRESOLVED")
    if len(chosen)==1:
        np.save(f"frontier-{s}-{r['step']}.npy",next(iter(chosen.values())))
    elif chosen:
        for j,t in chosen.items(): np.save(f"frontier-ambiguous-{s}-{r['step']}-{j}.npy",t)
    out.append(result)
    tmp=BASE/"frontier_tmp.json";tmp.write_text(json.dumps(out,indent=2)+"\n");tmp.replace(BASE/"one_reject_frontier_receipt.json")
    print(s,r["step"],result["status"],order[0][0],order[1][0],flush=True)
print("tested",len(out),"unique",sum(x["status"]=="UNIQUE_NUMERICAL" for x in out),
      "seconds",round(time.monotonic()-start,2))
