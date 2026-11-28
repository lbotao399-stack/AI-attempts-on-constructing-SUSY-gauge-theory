from pathlib import Path
import sys,json,contextlib,io
sys.path.insert(0,str(Path.cwd()))
s=Path('ifleft74-loop3/scout.py').read_text()
with contextlib.redirect_stdout(io.StringIO()):exec(s)
p2=(5,3,8,3); f=(6,3,8,4);g=(7,3,8,5);t=(7,2,7,5)
V1=V0|{t,f,g}
u=[p2,f,g,t];v=[(5,3,8,4),(6,3,8,5),(7,2,8,5)]
assert score(tuple(V1-T2))[0]==3
for i,h in enumerate(v):
 assert C[h]&V1==set(u[i:i+2])
 assert mm([co(h,x) for x in nb(h) if x not in V1])==[6,0,0]
 assert all(co(h,x)==(1,0) for x in nb(h))
for q in (p2,f,g,t):
 print(q,[e for e in sorted(Y) if C[e]&V1=={q}],mm([co(q,r) for r in nb(q) if tuple(sorted((q,r))) in pure]))
print('counts',sum(bool(q&V1) for q in C.values()),sum(bool(set(e)&V1) for e in pure))
for q,n,h in [(f,2,4),(g,4,2),(t,3,3)]:
 rest=[e for e in Y if C[e]&V1=={q}]
 assert len(rest)==n
 assert all(mm([co(e,w)for w in nb(e) if w!=q])==[7,0,0] for e in rest)
 assert mm([co(q,r) for r in nb(q) if tuple(sorted((q,r))) in pure])==[h,0,0]
