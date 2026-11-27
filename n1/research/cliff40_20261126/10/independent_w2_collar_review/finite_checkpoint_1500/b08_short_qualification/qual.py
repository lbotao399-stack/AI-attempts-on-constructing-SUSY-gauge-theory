"""Qualification-only 8-target-step gate and single 32-residence receipt."""
import argparse,json,sys,zlib
from pathlib import Path
from fractions import Fraction
V2="207321d9c63633f4b9a9c39f0d298fd3091f98e0078a39fde21f9b94ebb6beb4"
def load(v2):
 import hashlib,importlib.util
 if hashlib.sha256(v2.read_bytes()).hexdigest()!=V2: raise ValueError("wrong v2")
 spec=importlib.util.spec_from_file_location("ward_v2",v2)
 mod=importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
 return mod
def identity(v,native,mass,seed,job):
 m=v.manifest(native); t=v.bind(mass,seed,job,m)
 p=dict(full_v2_manifest_sha256=t.pop("manifest_sha256"),full_runner_sha256=V2,qualification_runner_sha256=v.sha(Path(__file__).read_bytes()),pure_warmup=m["pure_warmup"],gate_steps=8,receipt_steps=32,clip=m["clip"],purpose="qualification-only")
 t.update(protocol="B08-direct-qualification-v1",qualification_only=True,qualification_manifest_sha256=v.sha(v.enc(p)),full_v2_manifest_sha256=p["full_v2_manifest_sha256"])
 return m,t,p
def verify(v,fp,m,t):
 expected=[("start",0,0),("gate",8,8),("qualification_batch",40,32)]; n=0
 for row in fp:
  raw,crc=row.rstrip(b"\n").rsplit(b" ",1)
  v.need(crc==str(zlib.crc32(raw)).encode(),"bad CRC")
  r=json.loads(raw,object_pairs_hook=v.strict_pairs)
  for k,x in t.items(): v.need(type(r.get(k)) is type(x) and r[k]==x,"wrong "+k)
  v.need(n<len(expected) and (r.get("kind"),r.get("step"),r.get("observed_steps"))==expected[n],"bad event or incomplete gate")
  v.need(not ({"base","endpoints","weight","reweight"}&r.keys()),"legacy/reweighted qualification")
  v.checkmark(r["current"],t["mass_exact"])
  if n:
   nn=expected[n][2]
   for k in ("accepted","negative"): v.need(type(r[k]) is int and 0<=r[k]<=nn,"bad "+k)
   v.need(v.finite(r["max_trial_residual"]) and 0<=r["max_trial_residual"]<=1e-8 and v.finite(r["min_trial_pivot"]) and 0<r["min_trial_pivot"],"failed proposal")
   v.need(t["mass_exact"]!="0" or r["negative"]==0,"bad mass-zero orientation")
   if n==2:
    C=int(m["clip"]); v.need(all(v.finite(x) and abs(x)<=32*C for k in ("sum_abs_clipped","sum_signed_clipped") for x in v.flat(r[k])),"bad bounded sum")
    v.need(all(type(x) is int and 0<=x<=32 for x in v.flat(r["clip_hits"])),"bad clip counts")
    v.need(t["mass_exact"]!="0" or r["sum_abs_clipped"]==r["sum_signed_clipped"],"bad mass-zero pair")
  n+=1
 v.need(n==3,"incomplete qualification")
 return dict(qualification_only=True,gate_steps=8,receipt_steps=32,evidence="execution-health-only",full_run_rows=0)
def prospect(v,native,m,t):
 sys.path.insert(0,str(native.resolve()))
 import numpy as np
 from markov import emit
 from wilson_gauge import geometry,initial,sweep
 from ward_sample import measure
 mass=v.mass64(t["mass_exact"]); cap=int(m["clip"]); geo=geometry(m["N"]); rng=np.random.default_rng(t["seed"])
 u=initial(m["N"],rng,t["hot"])
 def mark(u):
  x=measure(u,geo,mass,tuple(t["source_sites"])); v.checkmark(x,t["mass_exact"]); return x
 for _ in range(m["pure_warmup"]): sweep(u,geo,m["beta"],rng)
 cur=mark(u); emit(dict(t,kind="start",step=0,observed_steps=0,current=cur))
 for kind,first,length in [("gate",1,8),("qualification_batch",9,32)]:
  acc=neg=0; residual=0.; pivot=float("inf")
  plain=np.zeros((3,3,2)); signed=plain.copy(); hits=np.zeros((3,3,2),int)
  for _ in range(length):
   cand=u.copy(); sweep(cand,geo,m["beta"],rng,float(Fraction(m["fraction"]))); proposed=mark(cand)
   take=bool(np.log(rng.random())<proposed["log_abs_pf"]-cur["log_abs_pf"])
   if take: u,cur=cand,proposed
   acc+=take; neg+=cur["sign"]<0
   residual=max(residual,proposed["source_residual"]); pivot=min(pivot,proposed["minimum_abs_pivot"])
   if kind=="qualification_batch":
    a=np.asarray(cur["channels"]); c=np.clip(a,-cap,cap); plain+=c; signed+=cur["sign"]*c; hits+=abs(a)>cap
  rec=dict(t,kind=kind,step=first+length-1,observed_steps=length,current=cur,accepted=acc,negative=neg,max_trial_residual=residual,min_trial_pivot=pivot)
  if kind=="qualification_batch": rec.update(sum_abs_clipped=plain.tolist(),sum_signed_clipped=signed.tolist(),clip_hits=hits.tolist())
  emit(rec)
if __name__=="__main__":
 p=argparse.ArgumentParser(); p.add_argument("v2",type=Path); p.add_argument("native",type=Path); p.add_argument("mode",choices=("dry","verify")); p.add_argument("--mass",required=True); p.add_argument("--seed",type=int,required=True); p.add_argument("--job",required=True); p.add_argument("--file",type=Path)
 a=p.parse_args(); v=load(a.v2); m,t,p=identity(v,a.native,a.mass,a.seed,a.job)
 if a.mode=="dry": print(v.enc(dict(record_identity=t,qualification=p,native_sampling_started=False)).decode())
 else:
  with a.file.open("rb") as f: print(v.enc(verify(v,f,m,t)).decode())
