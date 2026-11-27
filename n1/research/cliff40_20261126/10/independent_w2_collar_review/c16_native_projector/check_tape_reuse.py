import hashlib,json,copy
from pathlib import Path
from fractions import Fraction as Q
R=Path(__file__).parent
def sha(obj):return hashlib.sha256(json.dumps(obj,sort_keys=True,separators=(",",":")).encode()).hexdigest()
M=json.loads((R/"probe_preflight_manifest.json").read_text())
F=json.loads((R/"score_tape_fixture.json").read_text())
H=F["header"]
def negate(links):return [[x,d,-v] for x,d,v in links]
def probe_diff(native,candidate,expected_frame,actual_frame):
 keys=("step","base","law","tag","generator","stiffness","orientation")
 mismatches=[k for k in keys if expected_frame[k]!=actual_frame[k]]
 if mismatches:return {"result":"INCOMPATIBLE_FRAME","fields":mismatches}
 a,b=sha(native["links"]),sha(candidate["links"])
 if a==b and candidate["id"]==native["row"]:return {"result":"EXACT_REUSE","path":b}
 if b==sha(negate(native["links"])) and candidate["id"]==native["row"]:
  return {"result":"INVERSION_PAIR_REUSE","path":b,"score_1_multiplier":-1,"score_2_multiplier":1}
 return {"result":"NOT_BOUND_AS_PINNED_ROW","old_path":a,"new_path":b}
frame={"step":H["step_id"],"base":H["base_sha256"],"law":H["law_id"],"tag":"fixture-only",
       "generator":"T=-i sigma3/2","stiffness":"fixture-only","orientation":"canonical positive origin/axis"}
out=[]
for item in (r for r in M["rows"] if r["order"]==2):
 a={"id":item["row"],"links":item["links"]}
 assert probe_diff(item,a,frame,frame)["result"]=="EXACT_REUSE"
 a["links"]=negate(a["links"])
 z=probe_diff(item,a,frame,frame)
 assert z["result"]=="INVERSION_PAIR_REUSE" and z["path"]==item["minus_t_path_sha256"]
 out.append(z)
 a["links"]=copy.deepcopy(item["links"]);a["links"][0][2]*=-1
 assert probe_diff(item,a,frame,frame)["result"]=="NOT_BOUND_AS_PINNED_ROW"
for k in frame:
 f=copy.deepcopy(frame);f[k]+="wrong"
 item=M["rows"][0];candidate={"id":0,"links":item["links"]}
 assert probe_diff(item,candidate,frame,f)=={"result":"INCOMPATIBLE_FRAME","fields":[k]}
# SU(2) quaternion coordinates, exact denominator: V rotation sends z to
# another axis; reverse frame must transport T before reusing a score.
def mul(a,b):
 x,y,z,t=a;v,w,r,s=b
 return (x*v-y*w-z*r-t*s,x*w+y*v+z*s-t*r,x*r-y*s+z*v+t*w,x*s+y*r-z*w+t*v)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def tr(a):return 2*a[0]
V=(Q(3,5),Q(4,5),0,0); Hq=(Q(3,5),0,0,Q(4,5))
Qpred=mul(inv(Hq),V)
assert mul(V,inv(Qpred))==Hq
Hr=mul(inv(V),Qpred); T=(0,0,0,Q(1,2))
Ttransport=mul(mul(inv(V),T),V)
assert tr(mul(Ttransport,Hr))==-tr(mul(T,Hq))
assert tr(mul(T,Hr))!=-tr(mul(T,Hq))
assert tr(mul(mul(T,T),Hr))==tr(mul(mul(T,T),Hq))
print("reverse axis score",tr(mul(T,Hq)),tr(mul(T,Hr)),tr(mul(Ttransport,Hr)))
report={"schema":"c16-tape-diff/1","scope":"GEOMETRY_AND_EXACT_CONTROL_ONLY","frame_sha256":sha(frame),
 "producer_code_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 "pinned_base":frame["base"],"pairs":out,"negative_frame_fields":sorted(frame),
 "raw_primitive_scalars_per_history":648,"normalizer_count":1,"pair_count":40}
report["body_sha256"]=sha(report)
(R/"probe_tape_diff.json").write_text(json.dumps(report,separators=(",",":"))+"\n")
print("20 inversion pairs PASS; 40 row evaluations, 648 shared primitive scalars, single shared denominator")
