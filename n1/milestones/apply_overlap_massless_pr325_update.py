#!/usr/bin/env python3
"""Apply the reviewed, merged PR 325 under unchanged map 1.6.0."""
import sys, json, copy, importlib.util
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha1
MAIN="f5a70c8095f2c7d8b055e1ace2926872500021e4"
BASE="ce50b6b33b165eabd3f683f7c0987aaa98b5963c"
BASE_LEDGER="cd7cac793999bb15999859f902ad17de84ef4c99"
R="adjoint_overlap"
PINS=[["ward_mass_calibrated_domains.md","847d363ac6a1bc8c273dcc58bf1f90abe32a4275"],["ward_mass_calibration_review.md","8d34f44ede16e09f7d9f182c74fc37f1fd919861"],["ward_mass_compact_residue.md","07ae48c4ee037b91b210932b6d5b2c05734268b9"],["ward_mass_domain_review.md","ce993e586e8e3fd164be31aedf70f20e5abb9fa4"],["ward_mass_thermal_signs.md","9f793a490aa6be6d54071f1882c6fe4d77d57d98"],["check_ward_mass_independent_scalar.py","d078aabf2c7032378851942bb7df67927e55c2f5"]]
EXPECTED={"native_original":25,"native_corners":26,"wilson_majorana":Q(1012,25),R:Q(181,5)}
def need(v,msg):
 if not v: raise ValueError(msg)
def blob(raw):return sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
def manager(path):
 s=importlib.util.spec_from_file_location("manage",path)
 m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
def build(before,M,tree):
 need(not M.validate(before),"Input validation")
 prev=M.assess(before)
 need(prev["route_scores"]==EXPECTED,"Wrong prior route scores")
 j=copy.deepcopy(before)
 j["assessed_main"]=MAIN;j["assessed_main_tree"]=tree
 j["main_evidence_commits"].append(MAIN)
 j["route_assessment_scopes"][R].update(assessed_main=MAIN,latest_scope_review_commit=MAIN)
 specs=[
  ("proof_note","Full common computable logarithmic family, actual absolute determinant bounds and original exact physical zero"),
  ("scope_review","Separate independent scope review of all original B08.2–B08.4 provisions"),
  ("proof_note","Complete fixed-volume actual collar/Pfaffian clover residue"),
  ("scope_review","Separate physical sign and scope audit, including N=6 adjacent brackets"),
  ("proof_note","Cofinal and finite-period strict thermal signs at the original currents"),
  ("verification_script","Independent outward-rounded thermal replay; not an interacting integral evaluation")]
 refs=[]
 for (f,sha),(kind,scope) in zip(PINS,specs,strict=True):
  p="n1/research/overlap_adjoint_20261205/"+f;i=MAIN+":"+p
  j["evidence"].append(dict(id=i,path=p,commit=MAIN,blob_sha=sha,kind=kind,availability="assessed_main",pull_request=325,url="https://github.com/"+before["repository"]+"/blob/"+MAIN+"/"+p))
  refs.append(dict(source=i,sections="Entire file",scope=scope))
 b=next(m for m in j["milestones"] if m["id"]=="B08")
 nodes={}
 def walk(q):
  nodes[q["id"]]=q
  for y in q.get("credit_parts",[]):walk(y)
 walk(b)
 leaves=["B08.2.1","B08.2.2.1","B08.2.2.2"]+[f"B08.3.{i}" for i in range(1,7)]+["B08.4"]
 parents=["B08.2.2","B08.2","B08.3"]
 claims={
  "B08.2.1":"One computable common K0 gives positive partition and regular physical Ward domains at every admitted AP cutoff, with all finite source coefficients.",
  "B08.2.2.1":"Terminating validated Haar cubature and nested coupling intervals give an absolute lower bound on the actual compact normalized determinant at each N.",
  "B08.2.2.2":"At the predetermined zero bare mass the calibrated denominator is nonzero and all finite source/quotient responses are defined; the numerator is identically zero so the finite cutoff losses suffice for this exact tuning method.",
  "B08.4":"One single computable K0 and the exact m_N=0 sequence give a compatible interacting bare trajectory throughout the original prescribed cutoffs and physical units, with zero additive shift.",
  "B08.2.2":"The original physical determinant has an absolute anchor at every cutoff and the calibrated domains contain the actual exact critical mass with all responses used in the proof.",
  "B08.2":"The original physical finite Ward prescription is well posed on a common family with complete response and absolute physical conditioning sufficient at the tuned mass.",
  "B08.3":"The direct alternative proves exact original Ward mass zero at the same specified bare coupling at every admitted cutoff. No sign-bracket method is used."
 }
 for n in leaves+parents:
  x=nodes[n];old=x["routes"][R];need(old["status"]!="complete","Duplicate existing entry "+n)
  title=claims.get(n,"Direct original B08.3 alternative: exact physical Ward numerator zero and verified determinant nonzero on the same interacting bare family at every cutoff; no endpoint-sign method claimed.")
  evidence=copy.deepcopy(refs)
  x["routes"][R]=dict(status="complete",closure_note=title,closure_evidence=evidence,
    hypothesis_checks=["Actual original SU(2) adjoint overlap, complete Pfaffian minors and compact Haar/collar law, physical AP seam, cutoff 6 divides N with N at least 6, and original clover at N/3.",
     "Single selected K0 on original RC, both independent Ward histories, exact m_N=0 and complete normalized finite source response. No prescribed numerical or terminal coupling."],
    excluded_claims=["No B08.5 renormalized local-mass identification or fixed-resolution physical source bound; no RG reentry, supersymmetric continuum or different regulator."],
    next_action="Control the preserved physical normalized source hierarchy on the actual critical trajectory and identify the full local output mass.")
  x["evidence"].extend([ref for ref in evidence if ref not in x["evidence"]])
 b["evidence"].extend([r for r in refs if r not in b["evidence"]])
 b["routes"][R].update(closure_note="B08.1–B08.4 closed by the original Ward prescription and one regular actual exact-zero bare family at every required cutoff. B08.5 remains open.",
   remaining_condition="Prove actual critical source/locality domain and identify the original condition with the full renormalized local soft mass.",
   next_action="Prove full physical source control at terminal resolution along the same bare trajectory.")
 b["routes"][R]["closure_evidence"].extend(refs)
 rr=M.rational_record
 j["assessment_updates"].append({"commit":MAIN,"previous_assessment":BASE,
   "change_type":"reviewed_overlap_B08_2_B08_3_B08_4_exact_massless_family",
   "summary":"Merged actual PR #325 closes original overlap B08.2, B08.3 (direct exact-root alternative), B08.4 for +3/5; all original gates and dependencies unchanged. Same-atoms independent private proof already covered partial inputs and receives no extra credit.",
   "route_point_deltas_rational":{r:rr(Q(3,5) if r==R else 0) for r in EXPECTED},
   "accounting_only_point_deltas_rational":{r:rr(0) for r in EXPECTED},
   "completed_route_atoms":[R+":"+n for n in leaves],"completed_conjunctions_without_extra_credit":[R+":"+n for n in parents]})
 j["review_scope"]+=" Independently reviewed merged PR #325 supplies original overlap B08.2–B08.4 through the direct, actual massless route on a single selected bare coupling family. The proof does not close B08.5 or change another route."
 err=M.validate(j);need(not err,repr(err))
 a=M.assess(j)
 need(a["route_scores"]==EXPECTED|{R:Q(184,5)},"Unexpected scores")
 need(a["main_only_route_scores"]==prev["main_only_route_scores"]|{R:prev["main_only_route_scores"][R]+Q(3,5)},"Unexpected main-only score")
 return j
def main():
 x,mp,tree,out=sys.argv[1:];x=Path(x).read_bytes();need(blob(x)==BASE_LEDGER,"Wrong baseline blob")
 M=manager(mp);j=build(json.loads(x,parse_float=Q),M,tree);o=Path(out);o.mkdir(parents=True,exist_ok=True)
 for n,v in {"ledger.json":M.exact_json(j)+"\n",**M.products(j)}.items():(o/n).write_text(v)
 print(M.exact_json(M.assess(j)["route_scores"]))
if __name__=="__main__":main()
