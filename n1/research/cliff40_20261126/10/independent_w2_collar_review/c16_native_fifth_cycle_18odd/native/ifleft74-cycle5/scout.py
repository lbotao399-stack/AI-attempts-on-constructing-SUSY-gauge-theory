from pathlib import Path
from hashlib import sha256
import sys,contextlib,io,itertools,json
sys.path.insert(0,str(Path.cwd()))
with contextlib.redirect_stdout(io.StringIO()):exec(Path('ifleft74-cycle4/scout.py').read_text())
BASE=V2
base,P0,E0,C0=score(tuple(BASE-T2));assert base==4
roots={q:('base',i) for i,r in enumerate(C0)for q in r}
family={('e',f):G for f,G in C.items()}|{('d',q):set(q) for q in pure}
old={k:{roots[x]for x in t&BASE}for k,t in family.items()}
assert all(len(t)<=1 for t in old.values())
source={k:sorted((q,co(k[1],q)[1])for q in nb(k[1]) if co(k[1],q)[1]) if k[0]=='e' else [] for k in family}
remain=sorted(L-BASE)
touch={v:{k for k,t in family.items()if v in t}for v in remain}
def trial(a):
 V=set(a); seen=set.union(*(touch[v]for v in V))
 E={k:(family[k]&V)|old[k]for k in seen}
 K=set(roots.values())|V
 def f(q):return q if parent[q]==q else f(parent[q])
 parent={q:q for q in K};count=0
 for h,e in E.items():
  t=list(e)
  for q in t[1:]:
   i,j=f(t[0]),f(q)
   if i==j:count+=1
   else:parent[i]=j
 r=f(roots[p1]);linked=all(f(v)==r for v in V)
 return base+count,linked,[k for k,e in E.items()if len(e)>1]
rem=set(remain)
nbr={v:set()for v in set(roots.values())|rem}
for k in family:
 e=(family[k]&rem)|old[k]
 for v in e:nbr[v]|=e-{v}
cur={frozenset()}
result=[];sizes={}
for c in range(1,len(rem)+1):
 D=set()
 for A in cur:
  rg={roots[p1]} | {q for v in A for q in nbr[v] if q not in rem}
  avail=set.union(*(nbr[v] for v in A|rg)) & rem - A
  for v in avail:D.add(A|{v})
 for a in sorted(map(sorted,D)):
  n,yes,H=trial(a);assert yes
  if n<=base:continue
  V=BASE|set(a)
  m,Ps,E,CC=score(tuple(V-T2));assert m==n and any(p1 in p and set(a)<=p for p in CC)
  U=[(f,sorted(set(s)))for f,s in Ps if set(a)&set(s)]
  dd=[r for r in E if set(r)&set(a)]
  marks=[(k,source[k])for k in H if source[k]]
  result.append(dict(add=a,rank=n,evens=U,direct=dd,marked=marks,arity=max([len(x[1])for x in U]+[2]),touches_p2=any((5,3,8,3) in s for f,s in U)))
 sizes[c]={'connected_subsets':len(D),'rank_up_with_p1':len(result)}
 print(c,sizes[c],flush=True)
 cur=D
 if result:break
 if not cur:raise RuntimeError('connected region exhausted')
assert result
result.sort(key=lambda d:(-d['rank'],-len(d['marked']),-d['arity'],not d['touches_p2'],d['add']))
print(json.dumps(result[:16],indent=2))
Path('ifleft74-cycle5/geometry.json').write_text(json.dumps(dict(sizes=sizes,found=result,base_size=len(BASE-P),remaining=len(remain),parent=sha256(Path('ifleft74-cycle4/scout.py').read_bytes()).hexdigest()),indent=2)+'\n')
