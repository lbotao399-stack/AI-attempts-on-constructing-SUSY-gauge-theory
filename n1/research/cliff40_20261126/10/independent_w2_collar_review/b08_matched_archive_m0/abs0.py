"""Matched absolute-law m=0 finite import from 4-origin beta8 original #53."""
import argparse,gzip,hashlib,json,zlib
from collections import defaultdict
from decimal import Decimal as De,getcontext
from fractions import Fraction
from pathlib import Path
from itertools import permutations
import numpy as np
getcontext().prec=65
SEEDS=tuple(x for x in range(720000,720064) if x%16 in (2,3))
ORIG=(0,21,111,126)
PIN="255a915ed4e4f3d0443c83a619596054cf137558"
BASE=De("-0.00019290123456790122")
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def verify(path):
 b=path.read_bytes();assert blob(b)==PIN
 raw=gzip.decompress(b); data=defaultdict(list); seen=[]; all_m=set()
 for l in raw.splitlines():
  buf, crc=l.rsplit(b' ',1);assert zlib.crc32(buf)==int(crc)
  r=json.loads(buf,parse_float=De)
  assert r["N"]==6 and r["t"]==2 and tuple(r["source_sites"])==ORIG
  all_m.add(r["base"]["m"])
  for q in r.get("endpoints",[]):all_m.add(q["m"])
  s=r["seed"];seen.append((s,r["step"]))
  if s not in SEEDS:continue
  assert r["beta"]==8 and r["hot"]==bool(s%2) and r["base"]["m"]==BASE and r["pure_sweeps"]==256
  assert r["step"]==len(data[s])*32
  if r["step"]:
   assert r["kind"]=="batch" and r["batch_size"]==32 and r["fraction"]==0.5
   assert len(r["endpoints"])==2
   m0=[q for q in r["endpoints"] if q["m"]==0]
   assert len(m0)==1 and m0[0]["sign"]==1
   endpoint=m0[0]; base=r["base"]
   w=(endpoint["log_abs_pf"]-base["log_abs_pf"]).exp()
   assert w>0 and w.is_finite() and base["log_abs_pf"].is_finite() and base["sign"] in (-1,1)
   channels=endpoint["channels"]
   assert len(channels)==3 and all(len(x)==3 and all(len(y)==2 for y in x) for x in channels)
   vals=[w]+[w*v for probe in channels for row in probe for v in row]
   assert all(v.is_finite() for v in vals)
   data[s].append((r["step"],vals,endpoint["source_residual"],r["negative_base_states"]))
  else:
   assert r["kind"]=="start"
   data[s].append((0,None,None,None))
 assert len(seen)==64*129 and len(set(seen))==len(seen)
 assert tuple(sorted(data))==SEEDS and all(len(x)==129 for x in data.values())
 cap=Fraction(1,41472)
 assert [x for x in all_m if abs(Fraction(x))<=cap]==[0]
 return data,dict(blob_sha1=PIN,compressed_sha256=sha(b),uncompressed_sha256=sha(raw),
   overall_row_count=len(seen),only_target_mass_in_cap="0",source_sites=ORIG)
def add(xs):
 x=list(xs);return [sum(y[j] for y in x) for j in range(19)]
def wedge(c,t):return c[0]*t[1]-c[1]*t[0]
def estimate(s):
 z=s[0]
 out=[]
 for j in (1,7,13):
  c,t,p=([s[j+i+k]/z for k in range(2)] for i in (0,2,4))
  out.append(dict(mean=[c,t,p],D=wedge(c,t),B=wedge(t,p)))
 return out
def summarize(d,first,last):
 r={s:[x for x in lane if first<=x[0]<=last] for s,lane in d.items()}
 expected=len(range(first,last+1))//32
 assert all(len(v)==expected for v in r.values())
 group={l:[s for s in SEEDS if l=='both' or s%2==int(l=='hot')] for l in ("cold","hot","both")}
 sums={s:add(v[1] for v in lane) for s,lane in r.items()}
 raw=[v[1][0] for lane in r.values() for v in lane]
 mu=sum(raw)/len(raw)
 per={}
 for name,inds in group.items():per[name]=estimate(add(sums[s] for s in inds))
 pairs=defaultdict(list)
 for x,y in permutations(SEEDS,2):
  l,z=sums[x],sums[y]
  pairs[x%2,y%2].append([(wedge(l[k:k+2],z[k+2:k+4]),wedge(z[k+2:k+4],l[k+4:k+6])) for k in (1,7,13)])
 cross=[]
 for j in range(3):
  by=[sum(sum(v[j][i] for v in a)/len(a) for a in pairs.values())/4/(expected*mu)**2 for i in (0,1)]
  cross.append(dict(D=by[0],B=by[1]))
 return r, dict(window=[first,last],seed_ids=SEEDS,n_checkpoints_per_seed=expected,n_checkpoints_total=len(raw),
  max_source_residual=max(v[2] for lane in r.values() for v in lane),
  total_recorded_base_negative_states=sum(v[3] for lane in r.values() for v in lane),
  empirical_weight_min=min(raw),empirical_weight_max=max(raw),empirical_weight_mean=mu,
  relative_weight_normalization_Kish_diagnostic=sum(raw)**2/sum(x*x for x in raw),
  normalized_product_of_means=per,normalized_distinct_chain_products=cross,
  finite_leave_one_seed_full=[dict(omitted_seed=s,**estimate(add(sums[k] for k in SEEDS if k!=s))[2]) for s in SEEDS])
def bootstrap(r):
 # Both deliberately descriptive, conditional on observed archive; no confidence or gauge sampling.
 rng=np.random.default_rng(9862)
 a=np.asarray([[list(map(float,v[1])) for v in r[s]] for s in SEEDS])
 n=2048; S=a.sum(axis=1); m=np.empty((2,n,2))
 def pair(z):
  c,t,s=(z[j:j+2]/z[0] for j in (13,15,17))
  return [c[0]*t[1]-c[1]*t[0],t[0]*s[1]-t[1]*s[0]]
 for i in range(n):
  ids=[*rng.choice([0,2,4,6],4),*rng.choice([1,3,5,7],4)]
  m[0,i]=pair(S[ids].sum(axis=0))
  nblocks=a.shape[1]//8
  assert a.shape[1]%8==0
  ids=(rng.integers(0,a.shape[1],(8,nblocks,1))+np.arange(8))%a.shape[1]
  rep=a[np.arange(8)[:,None,None],ids].sum(axis=(0,1,2))
  m[1,i]=pair(rep)
 return dict(replications_each=n,columns=["D","B"],percentiles=[2.5,50,97.5],
  stratified_whole_chain=np.percentile(m[0],[2.5,50,97.5],axis=0).tolist(),
  within_chain_circular_blocks_8_checkpoints=np.percentile(m[1],[2.5,50,97.5],axis=0).tolist(),
  scope="Numerical finite-resample diagnostics only. Not certified sampling intervals.")
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument("archive",type=Path)
 a=p.parse_args();data,meta=verify(a.archive)
 r,summary=summarize(data,2049,4096)
 _,early=summarize(data,1,2048)
 print(json.dumps(dict(identity=meta,early=early,late=summary,late_bootstrap=bootstrap(r),
    scope="m=0 native reevaluation at checkpoint fields sampled at beta8 m_base=-1/5184; absolute importance ratio. No native m=0 chain or stationary inference."),indent=2,default=str))
if __name__=="__main__":main()

