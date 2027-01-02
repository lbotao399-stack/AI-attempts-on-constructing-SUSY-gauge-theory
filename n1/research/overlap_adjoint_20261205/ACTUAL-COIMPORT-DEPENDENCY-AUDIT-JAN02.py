#!/usr/bin/env python3
"""Static exact-blob dependency inventory. No compilation, source rewriting,
or choice among distinct historical variants. The report deliberately stops
at an unresolved ambiguous/missing import; it is not a full Lean closure."""
import argparse, collections, hashlib, json, pathlib, re, subprocess
p=argparse.ArgumentParser()
p.add_argument("repo",type=pathlib.Path)
p.add_argument("packet",type=pathlib.Path)
p.add_argument("--revision",default="0aaaa2bcfc610ded9eafad8036c438bb4ea571a0")
p.add_argument("--output",type=pathlib.Path,required=True)
p.add_argument("--alternative-root",type=pathlib.Path,action="append",default=[])
p.add_argument("--stage-exact-donors",type=pathlib.Path)
args=p.parse_args()
def git(*a):return subprocess.check_output(["git","-C",str(args.repo),*a])
def blob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def imports(b):return re.findall(r"^\s*import\s+([^\s]+)",b.decode(),re.M)
def declarations(b):
 return re.findall(r"^\s*(?:(?:noncomputable|private|protected)\s+)*(?:def|abbrev|theorem|lemma|structure|class|inductive)\s+([\w.\u0080-\uffff]+)",b.decode(),re.M)
r=git("rev-parse",args.revision).decode().strip()
tracked=collections.defaultdict(list)
for line in git("ls-tree","-r",r).decode().splitlines():
 rec,path=line.split("\t")
 if path.endswith(".lean"):tracked[pathlib.Path(path).stem].append((rec.split()[2],path))
packet={f.stem:f for f in args.packet.glob("*.lean")}
entries=["ActualExplicitTwoPhaseDirectProvenanceJan02","ActualIntrinsicRestoredOwnerRegroupJan02",
"ActualIntrinsicGlobalNestedIntegralJan02","ActualIntrinsicStandaloneBaseGBJan02",
"ActualIntrinsicMandatoryAffineClassReplayJan02","ActualIntrinsicAbsoluteOwnerReplayJan02",
"ActualLocalMaskNoOutsideReplayJan02","ActualCrossOwnerLocalProfileReplayJan02"]
queue=entries[:];seen=set();missing=[];ambiguous={};donors=[];providers={}
while queue:
 m=queue.pop()
 if m in seen:continue
 seen.add(m)
 if m.startswith(("Mathlib","Init","Lean","Std","Batteries","Aesop","Qq","YM.","Paper.","XuGap.")):continue
 if m in packet:b=packet[m].read_bytes()
 else:
  rows=tracked.get(m,[])
  hs={sha for sha,path in rows}
  if not rows:missing.append(m);continue
  if len(hs)>1:
   variants={}
   for h,path in rows:
    if h in variants:continue
    b=git("show",r+":"+path)
    assert blob(b)==h
    variants[h]={"path":path,"imports":imports(b),"declarations":declarations(b),
     "whitespaceNormalizedSHA256":hashlib.sha256(re.sub(r"\s+"," ",b.decode()).strip().encode()).hexdigest()}
   ambiguous[m]=variants;continue
  h,path=rows[0];b=git("show",r+":"+path)
  assert blob(b)==h
  donors.append({"module":m,"blob":h,"path":path})
  if args.stage_exact_donors:
   args.stage_exact_donors.mkdir(parents=True,exist_ok=True)
   (args.stage_exact_donors/(m+".lean")).write_bytes(b)
 providers[m]=imports(b);queue.extend(providers[m])
alt=collections.defaultdict(list)
for root in args.alternative_root:
 for f in root.rglob("*.lean"):
  if ".git" in f.parts or ".lake" in f.parts or f.stem not in missing:continue
  b=f.read_bytes();alt[f.stem].append({"blob":blob(b),"path":str(f.relative_to(root)),"sourceRoot":root.name})
imp=lambda m:sorted(n for n,v in providers.items() if m in v)
out={"trackedRevision":r,"entries":entries,"visitedNames":len(seen),"uniqueExactTrackedDonors":donors,
 "missing":[{"module":m,"importers":imp(m),"alternatives":alt[m]} for m in sorted(missing)],
 "ambiguous":{m:{"importers":imp(m),"variants":v} for m,v in sorted(ambiguous.items())}}
args.output.write_text(json.dumps(out,indent=2,ensure_ascii=False)+"\n")
