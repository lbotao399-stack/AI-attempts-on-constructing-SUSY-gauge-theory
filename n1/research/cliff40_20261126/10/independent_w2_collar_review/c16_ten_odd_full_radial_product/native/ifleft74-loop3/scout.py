from pathlib import Path
import sys,json,contextlib,io
sys.path.insert(0,str(Path.cwd()))
s=Path('ifleft74-loop2/scout.py').read_text()
with contextlib.redirect_stdout(io.StringIO()):exec(s)
B0=tuple(map(tuple,G['added']))+(d,)
V0=T2|set(B0)
for t in sorted(L-V0):
 rat, HH, EE, CC=score(B0+(t,))
 if not any(t in p and p1 in p for p in CC):continue
 VV=V0|{t}
 print(t,rat,[(f,S,mm([co(f,x) for x in nb(f) if x not in VV])) for f,S in HH if t in S],[(v,w) for v,w in EE if t in (v,w)], [(f,S,co(f,t),[co(f,q)[1] for q in nb(f)]) for f,S in HH if t in S and any(co(f,q)[1] for q in nb(f))],flush=True)
t=(7,2,7,5);VV=V0|{t}
print('new',[(f,co(f,t),mm([co(f,q) for q in nb(f) if q!=t])) for f in Y if C[f]&VV=={t}],mm([co(t,r) for r in nb(t) if tuple(sorted((t,r))) in pure]))
print('counts',sum(bool(q&VV) for q in C.values()),sum(bool(set(e)&VV) for e in pure))
