from pathlib import Path
import sys,contextlib,io,itertools
sys.path.insert(0,str(Path.cwd()))
with contextlib.redirect_stdout(io.StringIO()):exec(Path('ifleft74-cycle3/scout.py').read_text())
ro=[]
for z in sorted(L-V1):
 T=V1|{z}
 n,Ps,Es,Co=score(tuple(T-T2))
 if not any(p1 in p and z in p for p in Co):continue
 hit=[(f,len(p),p) for f,p in Ps if z in p]
 print(z,n,hit,[(a,b)for a,b in Es if z in (a,b)])
 ro.append((z,n,hit))
z=(7,4,7,5);V2=V1|{z}
print('counts',sum(bool(q&V2) for q in C.values()),sum(bool(set(e)&V2) for e in pure))
for x in (f,g,t,z,(7,3,6,5),(7,4,5,5),(7,2,5,5),(7,3,4,5)):
 U=[h for h in sorted(Y) if C[h]&V2=={x}]
 print(x,len(U),[mm([co(h,a)for a in nb(h)if a!=x])for h in U],mm([co(x,r) for r in nb(x) if tuple(sorted((x,r))) in pure]))
