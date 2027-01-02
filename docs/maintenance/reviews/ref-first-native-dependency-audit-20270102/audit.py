"""Inventory exact tracked source imports for the current direct fixed reference candidates.
Missing basenames are a source closure problem, not proof invalidity.
Do not build or download packages here."""
import subprocess as sp,re,collections,pathlib,json,argparse,hashlib
ap=argparse.ArgumentParser()
ap.add_argument('--repo',default='.')
ap.add_argument('--rev',default='4bdfc2e66e84f2767eaf084ee90b821a5eedc810')
ap.add_argument('--candidate-dir',action='append',default=[])
ap.add_argument('--output',default='audit.json')
args=ap.parse_args();repo=args.repo;rev=args.rev
run=lambda *x:sp.check_output(['git','-C',repo,*x],text=True)
idx=collections.defaultdict(dict)
for row in run('ls-tree','-r',rev).splitlines():
    h,path=row.split('\t',1)
    if not path.endswith('.lean'):continue
    sha=h.split()[2]
    key=pathlib.Path(path).stem
    idx[key].setdefault(sha,[]).append(path)
    draft=re.sub(r'-source-draft.*$','',key).replace('-','')
    if draft!=key:idx[draft].setdefault(sha,[]).append(path)
local={}
for d in args.candidate_dir:
    for p in pathlib.Path(d).glob('*.lean'):local[p.stem]=str(p)
roots=['ActualFirstDirectFixedGraphReentry432','ActualFirstFixedReferenceTableConstructor432']
todo=collections.deque((r,'ROOT') for r in roots); seen=set(); edges={}; missing=collections.defaultdict(set);ambiguous={};sources={}
external=('Mathlib','Lean','Init','Std','Batteries','Aesop','Qq','ProofWidgets')
while todo and len(seen)<350:
    name,src=todo.popleft()
    if name.split('.')[0] in external:continue
    if name in seen:continue
    seen.add(name)
    base=name.split('.')[-1]
    if base in local:
        p=local[base]; code=pathlib.Path(p).read_text(); sources[name]={'candidate':pathlib.Path(p).name,'sha256':hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()}
    else:
        possible=idx.get(base,{})
        if not possible:
            missing[name].add(src);continue
        # exact module path suffix if dotted; otherwise all basename candidates.
        if '.' in name:
            suffix=name.replace('.','/')+'.lean'
            filtered={k:[p for p in v if p.endswith(suffix)] for k,v in possible.items()}
            filtered={k:v for k,v in filtered.items() if v}
            if filtered:possible=filtered
        if len(possible)>1:
            ambiguous[name]={k:v[:5] for k,v in possible.items()}
            continue
        sha,ps=next(iter(possible.items()));p=ps[0]
        code=run('show',rev+':'+p)
        sources[name]={'path':p,'sha':sha,'same_blob_copies':len(ps)}
    imports=[]
    for line in code.splitlines():
        if line.startswith('import '):
            imports.extend(line.split()[1:])
        elif line.startswith('namespace ') or line.startswith('noncomputable section'):
            break
    edges[name]=imports
    for child in imports:todo.append((child,name))
for src,imports in edges.items():
    for name in imports:
        if name in missing:missing[name].add(src)
result={'pin':rev,'roots':roots,'sources':sources,'edges':edges,'missing':{k:sorted(v) for k,v in missing.items()},'ambiguous':ambiguous,'unvisited':list(todo)}
p=pathlib.Path(args.output);p.write_text(json.dumps(result,indent=2,sort_keys=True))
print('resolved',len(sources),'untracked',len(missing),'ambiguous',len(ambiguous),'remaining',len(todo))
for k,v in missing.items():print('MISSING',k,'<-',','.join(sorted(v)))
for k,v in ambiguous.items():print('AMBIGUOUS',k,len(v),'distinct blobs')
