import argparse, hashlib, io, json, math, sys, types
from pathlib import Path
from fractions import Fraction
import numpy as np

PIN="9862aa2a5fe6493ebf35960501100dab6570dc5f"
SOURCES={
 "wilson_gauge":"fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e",
 "hermitian":"3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013",
 "ward_sample":"888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d",
}
HOLONOMY="f5c85fd2b3e32cf493f6e7d7f6992b924c4bc2249e93c38ac88e537de63adf92"
FIELD_NPY="86409fbaf506a5d7e13a878cee713bf7631785331bec6e5dbdcef8f27c713049"
FIELD_RAW="f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d"
MARKS="6e463d5becba5d60d0d611d97a4fe4d6abe627c63bf9423c94322e5db3a923e1"
ANCHORS="7953ccdccd497f6a646e2db392fb6ec228658fe3aee83b815aa0b1506b1263d9"

def checked(path, wanted):
    b=path.read_bytes()
    if hashlib.sha256(b).hexdigest()!=wanted:
        raise ValueError(f"SHA256 mismatch: {path}")
    return b

p=argparse.ArgumentParser(description="No-solve frozen B08 pointwise enclosure; stdout JSON only")
for k in ("source-dir", "field", "holonomy-receipt", "mark-receipt"):
    p.add_argument("--"+k,required=True,type=Path)
p.add_argument("--anchors",type=Path,help="Optional pinned 6MB NPZ; confirms saved observations, no factorization")
a=p.parse_args()
# Pin exact source bytes before executing ANY project module.
inputs={k:checked(a.source_dir/(k+".py"),h) for k,h in SOURCES.items()}
field=checked(a.field,FIELD_NPY)
receipt=json.loads(checked(a.holonomy_receipt,HOLONOMY))
d=json.loads(checked(a.mark_receipt,MARKS))
anch=checked(a.anchors,ANCHORS) if a.anchors else None
if not (receipt["field_sha256"]==FIELD_RAW and receipt["seed"]==700050 and Fraction(receipt["normalized_holonomy_min_squared"])>Fraction(1,36)):
    raise ValueError("Holonomy pin inconsistent")
for k,content in inputs.items():
    m=types.ModuleType(k); m.__file__=str(a.source_dir/(k+".py")); sys.modules[k]=m
    exec(compile(content,m.__file__,"exec"),m.__dict__)
from wilson_gauge import geometry,curvature
from ward_sample import BIVECTOR,GAMMA,shifts,hop,projections
u=np.load(io.BytesIO(field),allow_pickle=False)
if u.shape!=(1296,4,4) or not np.isfinite(u).all() or hashlib.sha256(np.ascontiguousarray(u,dtype="<f8").tobytes()).hexdigest()!=FIELD_RAW:
    raise ValueError("Unexpected field bits/shape")
g=geometry(6);f,_=curvature(u,g)
diag={"anchors_checked":False}
if anch is not None:
    w,r=shifts(u,g); raw=[]; mark_errors=[]; errors=[]
    with np.load(io.BytesIO(anch),allow_pickle=False) as arch:
        for i,(k,mass) in enumerate(zip(("minus","center","plus"),(-1/2592,-1/5184,0))):
            x=arch[k]
            if x.shape!=(1296,4,3,12) or not np.isfinite(x).all():
                raise ValueError("Unexpected anchor")
            res=(4+mass)*x+hop(x,w,r);res[0]-=np.eye(12).reshape(4,3,12)
            errors.append(float(np.linalg.norm(res.ravel())))
            mark_errors.append(float(np.max(np.abs(projections(f,x,g)[2]-np.asarray(d["marks"])[i]))))
            raw.append(x)
    p2=float(np.linalg.norm(((raw[0]+raw[2]-2*raw[1])*(5184**2/2)).ravel()))
    if max(errors)>1e-10 or max(mark_errors)>1e-8 or p2>.541:
        raise ValueError("Anchor observations exceed engineering premises")
    diag={"anchors_checked":True,"float_residual_fro":errors,"float_mark_recompute_error":mark_errors,"float_p2_fro":p2}

c=np.einsum("xpi,pab->xaib",f,BIVECTOR,optimize=False)
t=np.einsum("xpi,pab->xaib",f[:,:3],GAMMA[1:],optimize=False)
s=np.einsum("xaib,bc->xaic",c,GAMMA[0],optimize=False)
o=np.einsum("pi,pab->iab",f[0],BIVECTOR,optimize=False)
op=[]
for k,r in enumerate((c,t,s)):
 rr=[]
 for M in (np.eye(4),GAMMA[0]):
  w=0
  for date,weight in (((2,1),) if k==0 else ((3,.5),(1,-.5))):
   q=np.einsum("xaib,jdl,la->xbidj",r[g[0][:,0]==date],o,M,optimize=False)
   w+=weight**2*np.vdot(q,q).real
  rr.append(float(math.sqrt(w)))
 op.append(rr)
y=np.array(d['marks']); h=1/5184;gamma=5/7776
E=1.25e-10+2*h**3*.541/(3*math.sqrt(3))
upper=np.ceil(np.array(op))+1
bound=upper*E/gamma+1e-8
coef=np.stack([y[1],(y[2]-y[0])/2,(y[2]+y[0])/2-y[1]])
r=np.sum(np.abs(coef[1:]),axis=0)+bound
z=coef[0]
iv=np.stack([z-r,z+r],axis=-1).reshape(6,2)
from itertools import product
vals=[(c*d-e*b,b*f-d*g) for c,e,b,d,g,f in product(*iv)]
# chi wedge T and T wedge S with the same arithmetic orientation as Ward.
ranges=np.array([np.min(vals,axis=0),np.max(vals,axis=0)]).T
out=dict(row_norms=op,row_norms_used=upper.tolist(),mass_interval_error=bound.tolist(),channel_intervals=iv.tolist(),determinant_intervals=ranges.tolist())
out.update(diag, source_commit=PIN, field_seed=700050, engineering_fp=True, cpu_factor_solves=0)
print(json.dumps(out,sort_keys=True,indent=2))

