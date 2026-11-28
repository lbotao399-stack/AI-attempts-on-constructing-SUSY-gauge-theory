from pathlib import Path
import sys,itertools,json,contextlib,io
sys.path.insert(0,str(Path.cwd()))
src=Path('ifleft74-loop/geometry.py').read_text()
with contextlib.redirect_stdout(io.StringIO()):exec(src[:src.index('base=score')])
G=json.loads(Path('ifleft74-loop/geometry.json').read_text());B=tuple(map(tuple,G['added'])); V=T2|set(B)
for h in range(1,4):
 out=[]
 for Q in itertools.combinations(sorted(L-V),h):
  r=score(B+Q)
  if r[0]>=2 and any(p1 in t and set(Q)<=t for t in r[3]):
   VV=V|set(Q); ro=[(f,q) for f,q in r[1] if set(q)&set(Q)]; DD=[(q,r) for q,r in r[2] if {q,r}&set(Q)]
   print(h,Q,ro,DD,[(f,q,co(f,q)) for f,qq in C.items() for q in nb(f) if qq&set(Q) and co(f,q)[1]],flush=True)
   out.append(Q)
 if out: break
print('COUNT',len(out))
d,=(out[0]);VV=V|{d}
for q in [(7,3,4,5),(7,2,5,5),(7,3,6,5),d]:
 print(q,[(f,mm([co(f,T) for T in nb(f) if T!=q])) for f in sorted(Y) if C[f]&VV=={q}],mm([co(q,r) for r in nb(q) if tuple(sorted((q,r))) in pure]))
print(8*sum(bool(qq&VV) for qq in C.values())+sum(bool(set(e)&VV) for e in pure))
