from pathlib import Path
import sys,io,contextlib,json
sys.path.insert(0,str(Path.cwd()))
with contextlib.redirect_stdout(io.StringIO()):exec(Path('ifleft74-cycle4/scout.py').read_text())
d=json.loads(Path('ifleft74-cycle5/geometry.json').read_text())['found'][11]
path=[(7,3,4,5),(8,3,4,4),(9,3,4,3),(9,4,5,3),(9,3,6,3),(8,3,6,4),(7,3,6,5)]
E=[(8,3,4,5),(9,3,4,4),(9,4,4,3),(9,4,6,3),(9,3,6,4),(8,3,6,5)]
NEW=V2|set(path[1:-1])
assert set(path[1:-1])==set(map(tuple,d['add'])) and not d['marked'] and d['rank']==5
for i,f in enumerate(E):
 assert C[f]&NEW==set(path[i:i+2])
 assert all(co(f,q)==(1,0)for q in nb(f))
 assert mm([co(f,u)for u in nb(f) if u not in NEW])==[6,0,0]
for q,k,h in zip(path,[2,2,3,4,2,1,1],[2,4,3,2,4,5,3]):
 ns=[e for e in Y if C[e]&NEW=={q}]
 assert len(ns)==k and all(mm([co(e,z) for z in nb(e) if z!=q])==[7,0,0]for e in ns)
 assert mm([co(q,r)for r in nb(q) if tuple(sorted((q,r))) in pure])==[h,0,0]
assert len(L-(NEW-P))==56
assert sum(bool(v&NEW)for v in C.values())==78 and sum(bool(set(e)&NEW)for e in pure)==70
assert len([(f,q)for f in Y if C[f]&NEW for q in nb(f)if co(f,q)[1]])==5
print('actual native fifth cycle path',path,'evens',E)
