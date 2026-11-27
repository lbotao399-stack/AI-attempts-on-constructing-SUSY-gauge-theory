"""Exhaustive numeric recovery of one 30/32 archive count, no chain."""
import copy,gzip,hashlib,json,time,zlib
from math import comb
from pathlib import Path
import numpy as np
from wilson_gauge import geometry,initial,sweep,curvature
a=Path('ward-a8-first.rows.gz').read_bytes()
assert hashlib.sha256(a).hexdigest()=='d9eabbd0014c470155659e30e36ffc57965a48836cda7ce9549795441a8ae806'
rows={}
for ln in gzip.decompress(a).splitlines():
 raw,crc=ln.rsplit(b' ',1);assert zlib.crc32(raw)==int(crc)
 r=json.loads(raw)
 if r['seed']==700050 and r['step'] in (0,32):rows[r['step']]=r
z,r=rows[0],rows[32]
assert (z['beta'],r['batch_size'],r['accepted'])==(8,32,30)
g=geometry(6); rng=np.random.default_rng(z['seed']);u=initial(6,rng,z['hot'])
for _ in range(z['pure_sweeps']):sweep(u,g,z['beta'],rng)
price=lambda x:float(curvature(x,g)[1]/(6*len(x)))
sha=lambda x:hashlib.sha256(np.ascontiguousarray(x,dtype="<f8").tobytes()).hexdigest()
assert sha(u)=='f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d'
tape=[]; v=u; count=0
t0=time.monotonic()
def propose(o,R):
    global count
    w=o.copy();sweep(w,g,r['beta'],R,r['fraction']);R.random();count+=1
    return w
for _ in range(32):
    tape.append(copy.deepcopy(rng.bit_generator.state))
    v=propose(v,rng)
tape.append(copy.deepcopy(rng.bit_generator.state))
aim=r['base']['plaquette_price']; opts=[]; kept={}
def rec(v,t,left,skip):
    assert time.monotonic()-t0<90,"partial search timebox, not unique"
    if left==32-t:
        skip=skip+tuple(range(t+1,33))
        error=abs(price(v)-aim); f=sha(v)
        opts.append((error,skip,f))
        if error<1e-12: kept[skip]=v
        return
    assert left<32-t
    R=np.random.default_rng(0); R.bit_generator.state=copy.deepcopy(tape[t])
    w=propose(v,R); assert R.bit_generator.state==tape[t+1]
    rec(w,t+1,left,skip)
    if left:rec(v,t+1,left-1,skip+(t+1,))
rec(u,0,2,())
assert len(opts)==comb(32,2) and len(kept)==1
s=sorted(opts); assert s[0][0]<1e-12<s[1][0]
np.save('frontier-700050-32.npy',next(iter(kept.values())))
out=dict(seed=700050,step=32,possibilities=len(s),sweeps=count,best=s[0],second=s[1],elapsed_s=time.monotonic()-t0,
         scope="Unique numerical match under fixed archived 30/32 counts, given pinned floating update. Native check separate. No new Markov transitions.")
Path('two_reject_700050_receipt.json').write_text(json.dumps(out,indent=2)+"\n");print(out,flush=True)
