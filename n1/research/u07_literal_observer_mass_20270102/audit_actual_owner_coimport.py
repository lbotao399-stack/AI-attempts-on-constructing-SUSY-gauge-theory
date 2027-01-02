from pathlib import Path
import subprocess,collections,json,argparse
parser=argparse.ArgumentParser()
parser.add_argument('--repo',required=True)
parser.add_argument('--sources',action='append',required=True,help='exact source-candidate directory in priority-free collection')
parser.add_argument('--out',required=True)
args=parser.parse_args()
repo=args.repo
pin='45ce40323324dbb3897467e97e394b13cbe824d3' 
git=lambda *a:subprocess.check_output(['git','-C',repo,*a],text=True)
aliases=collections.defaultdict(list)
for line in git('ls-tree','-r',pin).splitlines():
 meta,path=line.split('\t',1)
 if not path.endswith('.lean'):continue
 sha=meta.split()[2]
 stem=Path(path).stem
 keys={stem,stem.split('-source-draft')[0],stem.split('-source')[0]}
 if stem.startswith('Step05-'):keys.add('Step05'+stem[len('Step05-'):].split('-source')[0].split('-draft')[0])
 for k in keys:aliases[k].append((path,sha))
folders=[Path(p) for p in args.sources]
own=collections.defaultdict(list)
for folder in folders:
 for f in folder.glob('*.lean'):own[f.stem].append(f)
roots=['ActualLiveOwnerProfileLikelihoodSeamJan02','ActualNativePaperSelectedRowsJan02','ActualOldLocalOwnerRawMagnitudeLocalBox432','ActualOldNativeOwnerScheduledAffectedPrice432','ActualOldNativeSignedScheduledUnaffectedPhysicalMismatchDefect432','ActualOldNativeOwnerLocalEq106Reads432','ActualOldNativeAnnularRawPredictorArcValueJet432']
base=('Mathlib','Lean','Std','Init','Paper','Batteries','YM','Aesop','Qq','ProofWidgets')
todo=collections.deque(roots);seen=set();graph={};ambig={};missing=set();own_used={};tracked={};boundary=set();defs=collections.defaultdict(list)
# Never silently choose differing blobs. Missing/ambiguous retained as blocked.
while todo:
 k=todo.popleft()
 if k in seen:continue
 seen.add(k)
 if k.split('.')[0] in base:boundary.add(k);continue
 fs=own.get(k,[])
 if len(fs)==1:txt=fs[0].read_text();own_used[k]=str(fs[0])
 elif len(fs)>1:
  by=collections.defaultdict(list)
  for f in fs:by[f.read_text()].append(str(f))
  if len(by)>1:ambig[k]={'different_own_paths':[str(f) for f in fs]};continue
  txt=fs[0].read_text();own_used[k]=str(fs[0])
 elif k in aliases:
  sha=collections.defaultdict(list)
  for p,h in aliases[k]:sha[h].append(p)
  if len(sha)>1:ambig[k]={h:ps for h,ps in sha.items()};continue
  p=aliases[k][0][0];tracked[k]=p;txt=git('show',pin+':'+p)
 else:missing.add(k);continue
 deps=[]
 for line in txt.splitlines():
  if line.startswith('import '):deps+=line[7:].split('--',1)[0].split()
 graph[k]=deps;todo.extend(deps)
 for line in txt.splitlines():
  if line.startswith(('def actualOldRawPatchUnit432','abbrev ActualOldRawPatchEdge432','abbrev ActualOldRawPatchFace432','def actualOldFrameBoxConstant432','def rawPredictor432','structure RawPredictorGeometry')):
   defs[line.split()[1]].append(k)
res={'pin':pin,'roots':roots,'own_used':own_used,'tracked_unique':tracked,'project_dependency_boundary':sorted(boundary),'missing_exact_or_draft_alias':sorted(missing),'ambiguous_different_blobs':ambig,'imports':graph,'duplicate_names_to_resolve':{k:v for k,v in defs.items() if len(v)>1}}
Path(args.out).write_text(json.dumps(res,indent=2))
print('resolved',len(graph),'own',len(own_used),'tracked',len(tracked),'missing',len(missing),'ambiguous',len(ambig),'boundary',len(boundary),'duplicates',res['duplicate_names_to_resolve'])
for k in sorted(missing):print('MISSING',k)
for k in sorted(ambig):print('AMBIG',k,len(ambig[k]))
