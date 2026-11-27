import hashlib,json
from pathlib import Path
from fractions import Fraction as Q
from functools import reduce
from operator import add
import copy
ROOT=Path(__file__).parent
def sha(data):return hashlib.sha256(json.dumps(data,sort_keys=True,separators=(",",":")).encode()).hexdigest()
def serial_key(x,d):return tuple(x)+(d,)
P=ROOT/"probe_preflight_manifest.json"
M=json.loads(P.read_text())
P20=[r for r in M["rows"] if r["order"]==2]
IDS=[{"row":r["row"],"serial":r["serial"],"path_sha256":r["path_sha256"]} for r in P20]
LINKS=sorted({serial_key(x,d) for r in P20 for x,d,k in r["links"]})
L={e:i for i,e in enumerate(LINKS)}
assert len(LINKS)==324 and len(IDS)==20
ROSTER=[(f"control-{j}",100+j,0) for j in range(4)]
EXPECTED={"schema":"c16-native-weighted-score-tape/1",
 "scope":"SYNTHETIC_CONTROL",
 "source_commit":M["source_commit"],"probe_manifest_blob_sha256":hashlib.sha256(P.read_bytes()).hexdigest(),
 "producer_code_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 "base_sha256":M["base_sha256"],"step_id":"fixture-only-Gk-Gprev","law_id":"fixture-only-shared-signed-law",
 "weight_convention":"q>=0 sums to1, multiply by exact signed dμ/dq up to common nonzero scale",
 "trace_convention":"first=βpenalty/2 Tr(T VQ^-1), second=βpenalty/2 Tr(T² VQ^-1)",
 "rows":IDS,"links":[list(e) for e in LINKS],"roster":[list(x) for x in ROSTER]}
def require(ok,err):
 if not ok:raise ValueError(err)
def derive(t,expected):
 require(t.get("header")==expected,"HEADER_PINS")
 h=t["histories"]
 require([[a["id"],a["seed"],a["step_index"]] for a in h]==expected["roster"],"ROSTER_SEED")
 require(all(a.get("sample_key")==sha([a["id"],a["seed"],a["step_index"],expected["law_id"],expected["base_sha256"]]) for a in h),"HISTORY_LAW_OR_SEED")
 require(all(len(a["first"])==len(a["second"])==len(LINKS) for a in h),"LINK_SUPPORT_WIDTH")
 require("normalizers" not in t and all("normalizer" not in a for a in h),"ROW_NORMALIZER_FORBIDDEN")
 q=[Q(a["reference_mass"]) for a in h]; w=[Q(a["signed_ratio"]) for a in h]
 require(all(x>=0 for x in q) and sum(q)==1,"PROPOSAL_MASS")
 d0=sum(a*b for a,b in zip(q,w)); require(d0,"ZERO_SIGNED_DENOMINATOR")
 require(Q(t["shared_signed_d0"])==d0,"SHARED_SIGNED_DENOMINATOR")
 first=[list(map(Q,a["first"])) for a in h];second=[list(map(Q,a["second"])) for a in h]
 out=[]
 for r in P20:
  ks=[(L[serial_key(x,d)],k) for x,d,k in r["links"]]
  d1=d2=Q(0)
  for j in range(len(h)):
   a=sum(k*first[j][e] for e,k in ks);b=sum(k*k*second[j][e] for e,k in ks)
   d1+=q[j]*w[j]*a;d2+=q[j]*w[j]*(b+a*a)
  out.append(str((d1*d1-d0*d2)/(2*d0*d0)))
 return out
w=[4,-1,2,-2]
def fresh():
 h=[]
 for j,(id,seed,it) in enumerate(ROSTER):
  h.append({"id":id,"seed":seed,"step_index":it,
     "sample_key":sha([id,seed,it,EXPECTED["law_id"],EXPECTED["base_sha256"]]),
     "reference_mass":str(Q(abs(w[j]),9)),"signed_ratio":str(Q(w[j],abs(w[j]))),
     "first":[str(Q(((i+2)*(j+3))%11-5,16)) for i in range(len(LINKS))],
     "second":[str(Q(((i+3)*(j+4))%13-6,32)) for i in range(len(LINKS))]})
 return {"header":copy.deepcopy(EXPECTED),"histories":h,"shared_signed_d0":"1/3"}
v=fresh()
y=derive(v,EXPECTED)
assert y[0]=="-179/72" and len(set(y))==20
def refuse(f,e):
 z=copy.deepcopy(v); f(z)
 try:derive(z,EXPECTED)
 except ValueError as ex:assert str(ex)==e
 else:raise AssertionError(f"not rejected: {e}")
refuse(lambda z:z["histories"][0].update(seed=999),"ROSTER_SEED")
refuse(lambda z:z["header"]["rows"][1].update(path_sha256="forged"),"HEADER_PINS")
refuse(lambda z:z.update(shared_signed_d0="1/2"),"SHARED_SIGNED_DENOMINATOR")
refuse(lambda z:z.update(normalizers=["1/3"]*20),"ROW_NORMALIZER_FORBIDDEN")
refuse(lambda z:z["histories"][0].update(first=[]),"LINK_SUPPORT_WIDTH")
v["expected_responses"]=y
(ROOT/"score_tape_fixture.json").write_text(json.dumps(v,separators=(",",":"))+"\n")
(ROOT/"score_tape_expected_header.json").write_text(json.dumps(EXPECTED,separators=(",",":"))+"\n")
print("20 exact rows",y[0],"5 negative controls PASS","histories",len(v["histories"]))
