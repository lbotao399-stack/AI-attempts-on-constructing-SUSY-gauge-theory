from pathlib import Path
from fractions import Fraction as Q
import json, hashlib
from itertools import product
from collections import defaultdict
P=Path(__file__).with_name("finite_cutoff_gauge_probes_certificate.json")
c=json.loads(P.read_text()); N=c["period"]; planes=[tuple(p) for p in c["planes"]]
channels=[tuple(planes.index(tuple(k)) for k in p) for p in c["channels"]]
def digest(x):return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(",",":")).encode()).hexdigest()
base={"period":[N]*4,"default_link":"I","generator":c["generator"],"coordinate_convention":"positive origin, axis 0..3, sign +-1"}
def sparse_response(links):
 L={ (tuple(x),d):v for x,d,v in links}; assert len(L)==len(links)
 out=defaultdict(dict)
 # Push each link into the affected oriented unit plaquettes, then into the
 # four clover centers at that plaquette's corners.
 def shift(x,i,k):return x[:i]+((x[i]+k)%N,)+x[i+1:]
 for p,(a,b) in enumerate(planes):
  plaquettes=defaultdict(int)
  for (x,d),v in L.items():
   if d==a:plaquettes[x]+=v;plaquettes[shift(x,b,-1)]-=v
   if d==b:plaquettes[shift(x,a,-1)]+=v;plaquettes[x]-=v
  for x,v in plaquettes.items():
   if not v:continue
   for y in (x,shift(x,a,1),shift(x,b,1),shift(shift(x,a,1),b,1)):
    u,w=out[y].get(p,(0,0));out[y][p]=(u+v,w+v**3)
 Z=(0,0); rs=[0]*21; rt=[0]*21
 for D in out.values():
  for i,(a,b) in enumerate(channels):
   x,u=D.get(a,Z); y,w=D.get(b,Z)
   rs[i]+=x*y;rt[i]+=x*w+u*y
 return rs,rt
manifest={"scope":"geometric preflight only; no signed output-law response",
          "source_commit":"99659dfc3f2bd752fd64dc763bc05c4aa2155a59",
          "certificate_sha256":hashlib.sha256(P.read_bytes()).hexdigest(),
          "base_definition":base,"base_sha256":digest(base),"rows":[]}
for row,p in enumerate(c["probes"]):
 links=p["links"]; neg=[[x,d,-v] for x,d,v in links]
 q,f=sparse_response(links); assert (q,f)==sparse_response(neg)
 order=p["degree"]; obs=q if order==2 else f
 assert obs==c["integer_response_matrix"][row]
 manifest["rows"].append({"row":row,"serial":p["serial"],"order":order,
   "links":links,"path_sha256":digest(links),"minus_t_path_sha256":digest(neg),
   "symmetry":"t -> -t: equal even coefficient, opposite raw link directions",
   "response_row_sha256":digest(obs),"anchor_sha256":digest(base)})
M=[[Q(s)*Q(x) for x in rr] for s,rr in zip(c["response_row_scales"],c["integer_response_matrix"])]
B=[[Q(x) for x in rr] for rr in c["inverse_response_matrix"]]
def mv(mm,v):return [sum(a*b for a,b in zip(row,v)) for row in mm]
v=[Q(i,3) for i in range(1,22)]
assert mv(B,mv(M,v))==v
Mwrong=[[u*(-1 if (a==0)!=(b==0) else 1) for u,(a,b) in zip(rr,channels)] for rr in M]
out=mv(B,mv(Mwrong,v))
changed=[i for i,(a,b) in enumerate(channels) if (a==0)!=(b==0)]
assert len(changed)==5 and all(out[i]==-v[i] for i in changed)
assert all(out[i]==v[i] for i in range(21) if i not in changed)
manifest["detector_negative_control"]={"operation":"F_01 negated only","changed_channels":changed}
Path(__file__).with_name("probe_preflight_manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
print("native paths",20,"plus theta",1,"signed source words and inversion-pair exact; wrong orientation flips",changed)
