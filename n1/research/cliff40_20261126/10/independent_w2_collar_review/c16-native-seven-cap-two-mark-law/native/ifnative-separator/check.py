from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from collections import defaultdict,deque
import json
src0=Path('ifleft-right-p12caps/check.py');s=src0.read_text()
exec(s[:s.rfind('r=Q(1,25000)')])
A0=L|R|P; Y0=Y|Yr
F={('even',f):set(nb(f))&A0 for f in Y0}
F.update({('bond',e):set(e)&A0 for e in Whole if not(set(e)&Y0)})
adj={x:set()for x in A0}; proof=defaultdict(list)
for f,e in F.items():
 for x in e:
  adj[x]|=e-{x}
  for y in e-{x}:proof[x,y].append(f)
SL=set().union(*[set(nb(y))&A0 for y in Y if any(co(y,x)[1]for x in nb(y))])-P
SR=QR;p1=(5,3,4,3)
assert SL=={(6,3,4,4),(6,3,6,4),(5,3,6,3)} and len(SR)==3
def cut(left,right,removed):
 V=A0-set(removed); g=defaultdict(dict)
 def edge(x,y,c):g[x][y]=c;g[y].setdefault(x,0)
 for x in sorted(V):
  edge((x,0),(x,1),999 if x in left|right else 1)
  for y in sorted(adj[x]&V):edge((x,1),(y,0),999)
 so=('src',0);si=('sink',0)
 for x in sorted(left):edge(so,(x,0),999)
 for x in sorted(right):edge((x,1),si,999)
 O={x:dict(y)for x,y in g.items()}
 def reach(g,pred):
  seen={so}; que=deque([so])
  while que:
   u=que.popleft()
   for w,c in g[u].items():
    if c<=0 or w in seen:continue
    seen.add(w);que.append(w);pred[w]=u
  return seen
 val=0
 while True:
  pred={};seen=reach(g,pred)
  if si not in seen:break
  v=si;r=[]
  while v!=so:r.append((pred[v],v));v=pred[v]
  d=min(g[v][w] for v,w in r)
  assert d==1
  val+=d
  for v,w in r:g[v][w]-=d;g[w][v]+=d
 ss=[x for x in sorted(V) if (x,0) in seen and (x,1)not in seen]
 assert len(ss)==val
 used={u:{w:O[u][w]-c for w,c in a.items() if O[u][w]>c}for u,a in g.items()}
 paths=[]
 for _ in range(val):
  pred={};assert si in reach(used,pred);v=si;r=[]
  while v!=so:
   u=pred[v];r.append(v);used[u][v]-=1;v=u
  path=[v for v,d in reversed(r)if d==1 and v!='sink']
  assert path[0] in left and path[-1] in right and not (set(path)&set(removed))
  paths.append(path)
 for i,x in enumerate(paths):
  for y in paths[:i]:assert not(set(x)&set(y)-left-right)
 return val,ss,paths
def comps(V):
 seen=set();out=[]
 for r in sorted(V):
  if r in seen:continue
  C={r};q=[r]
  for u in q:
   for w in sorted(adj[u]&V-C):C.add(w);q.append(w)
  seen|=C;out.append(C)
 return out
w,sep,paths=cut(SL,SR,{p1});w0,s0,P0=cut(SL,SR,set())
for p in paths+P0:
 for x,y in zip(p,p[1:]):assert proof[x,y]
assert w==3 and w0==4
assert {p1,(5,4,3,3)} in F.values() # direct factor across the first pin after even elimination.
good={(5,3,8,3),(9,1,2,3),(9,3,8,3)}
X={p1}|good;CA,CB=sorted(comps(A0-X),key=len)
assert len(CA)==34 and len(CB)==130 and (NEW-P)<=CA and R<=CB
assert {x for _,x,_ in effective}<=CA and SR<=CB
assert not(good&({x for _,x,_ in effective}|SR))
assert len(F)==592+528 and len(Whole)==5264
groups={'A':[],'B':[],'W':[]}
for f,scope in F.items():
 assert not(scope&CA and scope&CB)
 side='A' if scope&CA else ('B' if scope&CB else 'W')
 if f[0]=='even':
  marks=sum(bool(co(f[1],v)[1])for v in nb(f[1]))
 else:marks=int(bool(co(*f[1])[1]))
 groups[side].append((f,sorted(scope),marks))
assert sum(sum(t[2]for t in X)for X in groups.values())==15
# third cut vertex exact full Haar elimination, keeps inside cap and outer odd joint.
u=(9,1,2,3);upin=(9,2,3,3);uout=(9,0,3,3)
UE=set(nb(u))&Y0
assert len(UE)==7 and upin in CA and uout in CB
assert len(set(nb(u))-UE)==1
assert all(co(u,b)==(1,0)for b in nb(u))
BGC={}
for y in UE:
 Fv=set(nb(y))&A0
 assert Fv in ({u},{u,upin},{u,uout})
 BGC[y]=mm([co(y,v)for v in nb(y) if v not in Fv])
assert sorted(BGC.values())==[[6,0,0],[6,0,0]]+[[7,0,0]]*5
assert all(co(y,v)==(1,0) for y in UE for v in set(nb(y))&A0)
ui,vi=Q(9999999999,10000000001),Q(200000,10000000001)
assert ui*ui+vi*vi==1 and 2*(1-ui)<Q(1,25000)**2
# Same rigorously verified finite-polynomial tails at seven F factors and exp(u).
from math import factorial as fac
import csv
fe=Q(16**25,fac(25)*fac(26))/(1-Q(16,26*27))
fk=50*Q(16**25,fac(25)*fac(26))/(1-Q(16,25*27))
xe=Q(1,fac(49))/(1-Q(1,50));xk=Q(49,fac(49))/(1-Q(1,49))
e0=7*fe+3*xe;e1=7*fk+3*xk+120*e0
assert e0<Q('2e-21') and e1<Q('1e-18')
def row(r):return list(zip(*[iter(map(Q,r))]*2))
def rat(x):return [str(-Q(up(-x[0]))),up(x[1])]
rp=Path('ifnative-separator/raw.csv')
W=[row(r)for r in csv.reader(rp.open())];assert len(W)==10
rows=[]
for p,q in zip(W[:5],W[5:]):
 rr=[(max(x[0],y[0]),min(x[1],y[1]))for x,y in zip(p,q)]
 assert all(x<=y for x,y in rr)
 V=rr[0][1]/(1-e0);E0=[e0*V,e1*V,e1*V]
 rows.append([a(t,(-v,v))for t,v in zip(rr,E0)])
s1,o1,o2,s2,ort=rows
assert s1==s2 and o1==o2 and o1[0][1]<ort[0][0]<ort[0][1]<s1[0][0]
odds=d(m(s1[0],s2[0]),m(o1[0],o2[0]))
th=scalar(sub(d(s1[1],s1[0]),d(o1[1],o1[0])),2)
assert odds[0]>1 and th[0]>0
def witness(P):return [[(x,y,proof[x,y])for x,y in zip(p,p[1:])]for p in P]
out=dict(scope='native 168 factor contexts, fixed p1 and three irreducible odd separators',minimal_width_fixed_p1=w,minimal_menger_paths=witness(paths),alternate_width_3_cut=sorted(good),source_odd_sets=[sorted(SL),sorted(SR)],left_odd_34=sorted(CA),right_odd_130=sorted(CB),owned_factor_summary={k:dict(evens=sum(f[0]=='even'for f,S,m in v),primitive=sum(f[0]=='bond'for f,S,m in v),source_marks=sum(m for f,S,m in v))for k,v in groups.items()},full_factor_ownership=groups,exact_one_separator_elimination_context=dict(oddd=u,active_cap=upin,outside=uout,output_thermal_jet='(T,Tk,0,0)',conditional_raw_T_K_and_port_K=list(map(lambda r:list(map(rat,r)),rows)),physical_cross_ratio=rat(odds),thermal_log_cross_derivative=rat(th)),native_joint_tensors_missing=['A34 four/six raw thermal-source slots at the same p1 and all three cut values','B130 four/six raw thermal-source slots at the same p1 and all three cut values'],complete_island_sign=False,sha={str(f.relative_to(Path.cwd())if f.is_absolute()else f):sha256(f.read_bytes()).hexdigest()for f in [Path(__file__),src0,rp,Path('ifnative-separator/solve.cpp'),Path('native48_orbit_shell_sixth_halves.json')]})
print(json.dumps(out,indent=2))
