import argparse,hashlib,json,math,sys,zlib
from pathlib import Path
from fractions import Fraction
PINS=dict(markov="5b70cee3e99be983ebc1793683accf4db98872d710723442e2e2643b67d23134",wilson_gauge="fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e",ward_sample="888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d",hermitian="3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013")
M=["0","-1/82944","-1/41472"]; S=[0,21,111,126]
T=14_120_000_000
R={"0":[0,1],"-1/82944":[-222399981598543,18446744073709551616],"-1/41472":[-222399981598543,9223372036854775808]}
def mass64(text):
 exact=Fraction(text)
 y=float(exact)
 if Fraction(y)<exact: y=math.nextafter(y,0.)
 need(Fraction(-1,41472)<=Fraction(y)<=0 and list(y.as_integer_ratio())==R[text],"mass64 rounding violates frozen inward pin")
 return y
def need(ok,why):
 if not ok: raise ValueError(why)
def sha(b): return hashlib.sha256(b).hexdigest()
def enc(o): return json.dumps(o,sort_keys=True,separators=(",",":"),allow_nan=False).encode()
def manifest(native):
 for f,h in PINS.items(): need(sha((native/(f+".py")).read_bytes())==h,"changed native "+f)
 return dict(protocol="B08-direct-abs-v2",commit="9862aa2a5fe6493ebf35960501100dab6570dc5f",source_sha256=PINS,runner_sha256=sha(Path(__file__).read_bytes()),beta=8,N=6,t=2,source_sites=S,pure_warmup=256,target_burn=256,keep=4096,stride=32,fraction="1/2",clip=str(T),clip_proof_anchor="834a:bounded_direct_mark; 1f9 proof",mass_binary64_ratio={k:list(mass64(k).as_integer_ratio()) for k in M},roster={m:[731002+16*i+256*j+k for i in range(4) for k in range(2)] for j,m in enumerate(M)})
def bind(mass,seed,job,m):
 need(mass in m["roster"] and seed in m["roster"][mass] and bool(job),"wrong roster or job")
 return {**{k:m[k] for k in ("protocol","beta","N","t","source_sites")}, "target":"same-mass-abs-pf","mass_exact":mass,"mass_binary64_ratio":m["mass_binary64_ratio"][mass],"seed":seed,"hot":bool(seed%2),"job":job,"manifest_sha256":sha(enc(m))}
def strict_pairs(p):
 d={}
 for k,v in p:
  need(k not in d,"duplicate JSON key")
  d[k]=v
 return d
def finite(x): return type(x) in (int,float) and math.isfinite(x)
def flat(a):
 need(type(a) is list and len(a)==3 and all(type(x) is list and len(x)==3 and all(type(y) is list and len(y)==2 for y in x) for x in a),"wrong mark shape")
 return [z for x in a for y in x for z in y]
def checkmark(c,mass):
 need(set(c)=={"m","sign","log_abs_pf","negative_even_inertia","minimum_abs_pivot","source_residual","plaquette_price","channels"},"wrong native mark schema")
 need(finite(c["m"]) and c["m"]==mass64(mass),"wrong evaluated mass")
 q=c["negative_even_inertia"]; s=c["sign"]
 need(type(q) is int and 0<=q<=7776 and (q-3888)%2==0 and type(s) is int and s==(-1 if ((q-3888)//2)%2 else 1) and (mass!="0" or s==1),"bad inertia/orientation")
 need(all(finite(c[k]) for k in ["log_abs_pf","minimum_abs_pivot","source_residual","plaquette_price"]) and c["minimum_abs_pivot"]>0 and 0<=c["source_residual"]<=1e-8 and all(finite(x) for x in flat(c["channels"])),"nonfinite or bad mark")
def verify(fp,tag,m):
 expected=[0]+list(range(m["target_burn"]+m["stride"],m["target_burn"]+m["keep"]+1,m["stride"])); n=0
 for row in fp:
  raw,crc=row.rstrip(b"\n").rsplit(b" ",1); need(crc==str(zlib.crc32(raw)).encode(),"bad CRC")
  x=json.loads(raw,object_pairs_hook=strict_pairs)
  for k,v in tag.items(): need(type(x.get(k)) is type(v) and x[k]==v,"changed "+k)
  need(not ({"base","endpoints","weight","reweight"}&x.keys()),"legacy/reweight")
  need(n<len(expected) and type(x.get("step")) is int and x["step"]==expected[n] and x.get("kind")==("start" if not n else "batch"),"bad/missing/duplicate step")
  checkmark(x["current"],tag["mass_exact"])
  if n:
   st=m["stride"]; clip=float(Fraction(m["clip"]))
   need(x.get("retained")==st and all(type(x.get(k)) is int and 0<=x[k]<=st for k in ("accepted","negative","retained")),"bad residence")
   need(all(finite(y) and abs(y)<=st*clip for k in ("sum_abs_clipped","sum_signed_clipped") for y in flat(x[k])),"bad clip sum")
   need(all(type(y) is int and 0<=y<=st for y in flat(x["clip_hits"])),"bad clip count")
   need(finite(x["max_trial_residual"]) and 0<=x["max_trial_residual"]<=1e-8 and finite(x["min_trial_pivot"]) and x["min_trial_pivot"]>0,"bad trial quality")
   need(tag["mass_exact"]!="0" or (x["negative"]==0 and x["sum_abs_clipped"]==x["sum_signed_clipped"]),"mass zero parity")
  n+=1
 need(n==len(expected),"incomplete")
 return dict(passed=n,retained=m["keep"],stationarity_claim=False)
def prospect(native,tag,m):
 sys.path.insert(0,str(native.resolve()))
 import numpy as np
 from markov import emit
 from wilson_gauge import geometry,initial,sweep
 from ward_sample import measure
 mass=mass64(tag["mass_exact"]); clip=float(Fraction(m["clip"]))
 rng=np.random.default_rng(tag["seed"]); geo=geometry(m["N"]); u=initial(m["N"],rng,tag["hot"])
 def mark(u):
  a=measure(u,geo,mass,tuple(S)); checkmark(a,tag["mass_exact"]); return a
 for _ in range(m["pure_warmup"]): sweep(u,geo,m["beta"],rng)
 c=mark(u); emit(dict(tag,kind="start",step=0,current=c))
 burn=m["target_burn"]; stride=m["stride"]
 for k in range(1,burn+m["keep"]+1):
  trial=u.copy(); sweep(trial,geo,m["beta"],rng,float(Fraction(m["fraction"]))); proposal=mark(trial)
  a=bool(np.log(rng.random())<proposal["log_abs_pf"]-c["log_abs_pf"])
  if a: u,c=trial,proposal
  if k<=burn: continue
  if (k-burn-1)%stride==0:
   accepted=negative=0; residual=0.; pivot=float("inf")
   plain=np.zeros((3,3,2)); signed=plain.copy(); hits=np.zeros((3,3,2),int)
  accepted+=a; negative+=c["sign"]<0
  residual=max(residual,proposal["source_residual"]); pivot=min(pivot,proposal["minimum_abs_pivot"])
  raw=np.asarray(c["channels"]); clipped=np.clip(raw,-clip,clip)
  hits+=np.abs(raw)>clip; plain+=clipped; signed+=c["sign"]*clipped
  if (k-burn)%stride==0:
   emit(dict(tag,kind="batch",step=k,current=c,retained=stride,accepted=accepted,negative=negative,
    max_trial_residual=residual,min_trial_pivot=pivot,sum_abs_clipped=plain.tolist(),sum_signed_clipped=signed.tolist(),clip_hits=hits.tolist()))
if __name__=="__main__":
 p=argparse.ArgumentParser(); p.add_argument("native",type=Path); p.add_argument("op",choices=("manifest","dry","verify","run")); p.add_argument("--mass"); p.add_argument("--seed",type=int); p.add_argument("--job"); p.add_argument("--file",type=Path); p.add_argument("--execute-sampling",action="store_true")
 a=p.parse_args(); m=manifest(a.native)
 if a.op=="manifest": print(enc(m).decode()); sys.exit()
 tag=bind(a.mass,a.seed,a.job,m)
 if a.op=="dry": print(enc(tag).decode())
 elif a.op=="verify":
  with a.file.open("rb") as f: print(enc(verify(f,tag,m)).decode())
 elif not a.execute_sampling: p.error("offline only without explicit --execute-sampling")
 else: prospect(a.native,tag,m)
