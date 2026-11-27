"""Read archived negative Pf witnesses, decode field bytes, prove mass-zero orientation."""
import argparse,base64,gzip,hashlib,json,zlib
from collections import defaultdict
from decimal import Decimal
from fractions import Fraction as F
from pathlib import Path
import numpy as np
PINS=["122c84857b061cb57d70aa39955283a4a0ee2fd7c3a6b217f088e59a25c0ccbd",
      "29857f3a0def7148401516dab5439ac4c73aec3174626d64c1bacaf11deb9ee0"]
def sha(d):return hashlib.sha256(d).hexdigest()
def records(p,want):
 b=p.read_bytes();assert sha(b)==want
 out=[]
 for l in gzip.decompress(b).splitlines():
  raw,crc=l.rsplit(b' ',1);assert zlib.crc32(raw)==int(crc)
  out.append((raw,json.loads(raw,parse_float=Decimal)))
 return out
def qmul(a,b):
 w,x,y,z=a; W,X,Y,Z=b
 return w*W-x*X-y*Y-z*Z, w*X+x*W+y*Z-z*Y, w*Y+y*W+z*X-x*Z, w*Z+z*W+x*Y-y*X
def holo(q):
 q=q.reshape(6,6,6,6,4,4)
 stats=[]
 for x,y,z in np.ndindex(6,6,6):
  h=(F(1),F(0),F(0),F(0))
  for t in range(6):
   h=qmul(h,tuple(F(float(v)) for v in q[t,x,y,z,0]))
  stats.append(h[0]**2/sum(v*v for v in h))
 assert min(stats)>0
 return min(stats)
def main():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument("inertia",type=Path);p.add_argument("ordinary",type=Path);p.add_argument("--output-dir",type=Path)
 a=p.parse_args()
 chunks=defaultdict(dict); iv={};cv={}; sv={}
 for d,r in records(a.inertia,PINS[0]):
  k=r["seed"]; assert r["job"]=="5802500"
  if r["kind"]=="field_chunk":
   m=(k,r["storage"]);assert r["offset"] not in chunks[m]
   chunks[m][r["offset"]]=base64.b64decode(r["payload"],validate=True)
  elif r["kind"]=="input":iv[k]=r
  elif r["kind"]=="certificate":cv[k]=(sha(d),r)
  elif r["kind"]=="factor":sv[k]=sv.get(k,0)+1
 assert set(iv)==set(cv)=={810019,810011} and set(sv.values())=={2}
 sample=defaultdict(list)
 for d,r in records(a.ordinary,PINS[1]):
  if r["seed"] in iv:sample[r["seed"]].append((sha(d),r))
 out={}
 for s in sorted(iv):
  i=iv[s];ch,c=cv[s];assert c["normalized_sample_certified"] and c["sign"]==-1
  rh,r=sample[s][0]
  assert r["kind"]=="start" and r["step"]==0 and r["hot"] is True
  assert r["base"]["m"]==Decimal(c["mass"].split("/")[0])/Decimal(c["mass"].split("/")[1])
  assert r["base"]["sign"]==c["sign"] and r["base"]["negative_even_inertia"]==c["negative"]
  assert r["beta"]==i["beta"]==8 and r["pure_sweeps"]==i["pure_sweeps"]==256
  assert r["base"]["plaquette_price"]==i["plaquette_price"]
  body={}
  for st,v in (("f64","float64"),("i32","int32")):
   cs=[];off=0
   for x,b in sorted(chunks[s,st].items()):
    assert x==off
    off+=len(b);cs.append(b)
   body[st]=zlib.decompress(b"".join(cs))
   expected=i[v]
   assert sha(body[st])==expected["sha256"] and len(body[st])==expected["byte_length"] and off==expected["compressed_bytes"]
  assert sha(body["i32"])==c["integer_quaternion_sha256"]
  q=np.frombuffer(body["f64"],dtype="<f8").reshape(i["shape"])
  assert q.shape==(1296,4,4) and np.isfinite(q).all()
  h=holo(q); positive_m=-h/54
  first=sample[s][1][1];assert first["step"]==32 and first["accepted"]==27 and first["negative_base_states"]==32
  out[s]=dict(m_negative=c["mass"],raw_inertia_proof_sha256=ch,ordinary_start_record_sha256=rh,
      ordinary_job=r["job"],normalized_sample_negative_even_inertia=c["negative"],negative_pf_sign=c["sign"],price=str(i["plaquette_price"]),
      field_f64_sha256=sha(body["f64"]),field_i32_sha256=sha(body["i32"]),
      step=0,exact_weak_positive_endpoint=str(positive_m), exact_min_normalized_temporal_scalar_squared=str(h),
      min_scalar_squared_approx=float(h),m_positive_approx=float(positive_m),
      first_batch_accepted=first["accepted"],first_batch_raw_underdetermined_leaves=201376)
  if a.output_dir is not None:
   for st,b in body.items():(a.output_dir/f"{s}.{st}").write_bytes(b)
 print(json.dumps(dict(raw_archive_sha256=PINS,fields=out,scope="Fixed field vacuum Pf sign bracket only, not a Ward determinant or corank-two certification. No solves, RNG, or chains."),indent=2))
if __name__=="__main__":main()

