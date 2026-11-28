from pathlib import Path
from collections import Counter,defaultdict
from hashlib import sha256
import json,sys
sys.path.insert(0,str(Path.cwd()))
exec(Path('if90-fullglue/check.py').read_text().split('# conditional separator density')[0])
Y=Yl-Yr; A=L|P
p1=(5,3,4,3); y1=(6,3,4,4); x2=(5,3,6,3); y2=(6,3,6,4)
S={y1,x2,y2}; T=P|S; assert len(L-S)==71 and S<=L
# Full source factorization, then restricted patch fixture holding 71+other outside at +e0.
by=defaultdict(list); full=[]; local=[]; raw=[]
for y in sorted(Y):
 atom=set(nb(y)); a=atom&T
 phase=any(co(y,z)[1] for z in atom)
 full.append((set(nb(y))&A,phase))
 if phase: raw.append(y)
 if a:
  row=(y,[(p,co(y,p)) for p in sorted(a)],mm([co(y,p) for p in atom-a]))
  by[len(a)].append(row)
  if phase:local.append(row)
assert set(raw)=={(4,3,4,3),(5,3,4,4),(5,3,6,4)}
assert local==[
 ((4,3,4,3),[(p1,(1,-1))],[3,0,0]),
 ((5,3,4,4),[(p1,(1,0)),(y1,(1,0))],[6,-1,1]),
 ((5,3,6,4),[(x2,(1,0)),(y2,(1,0))],[6,-1,1])]
assert len(by[1])==23 and by[2]==local[1:] and not any(x for n,x in by.items() if n>2)
pure=[e for e in El if not set(e)&Y]
assert len(pure)==250 and not any(co(*e)[1] for e in pure)
assert not any(set(e)<=T for e in pure)
profiles={}
for z in sorted(T):
 h,d,e=mm([co(z,x if y==z else y) for x,y in pure if z in (x,y) and not (set((x,y))<=T)])
 un=sorted(v[2][0] for v in by[1] if v[1][0][0]==z and v not in local)
 assert d==e==0
 profiles[z]=(h,un)
assert profiles[p1]==(3,[7,7])
assert profiles[y1]==(4,[7,7,7]) and profiles[x2]==(4,[3,7,7]) and profiles[y2]==(5,[7,7])
srcfree=[(v,False) for v,q in full if not q]+[(set(e)&A,False) for e in pure]
def cut_schedule(factors,keep):
 F=list(factors);o=[]
 while set().union(*(s for s,_ in F))-keep:
  V=set().union(*(s for s,_ in F))
  def joins(a):return [(b,h) for b,h in F if a in b]
  def near(a):return set().union(*(b for b,h in joins(a)))-{a}
  def key(a):
   N=near(a);return sum(not any(set((u,w))<=B for B,_ in F) for u in N for w in N if u<w),len(N),a
  a=min(V-keep,key=key);fs=joins(a);nodes=near(a);act=any(h for _,h in fs)
  F=[(b,h) for b,h in F if a not in b];F.append((nodes,act));o.append((a,len(nodes),act))
 return o
Z=cut_schedule(full+[(set(e)&A,False) for e in pure],P)
base=cut_schedule(srcfree,T)
assert len(Z)==74 and len(base)==71
J=dict(native_scopes=dict(C1_histogram=dict(Counter(len(s) for s,_ in full)),primitive=len(pure)),source_fields=local,patch_free_pins=sorted(P),patch_integrated_odds=sorted(S),source_free_bulk_odd_count=71,patch_profiles={str(k):v for k,v in profiles.items()},minfill_width=max(w for q,w,a in Z),full_marked_schedule_counts={str(k):v for k,v in Counter((w,a) for q,w,a in Z).items()},sourcefree_bulk_width=max(w for q,w,a in base),sourcefree_schedule_counts=dict(Counter(w for q,w,a in base)),check_shas={str(p):sha256(Path(p).read_bytes()).hexdigest() for p in ['native48_orbit_shell_sixth_halves.json','native48_orbit_shell_sixth_4ax_input_125.txt','native48_orbit_shell_sixth_4ax_input_131.txt','ifleft74/legendre.py','ifleft74/t41.txt','ifleft74/source.cpp']})
print(json.dumps(J,indent=2));Path('ifleft74/geometry.json').write_text(json.dumps(J,indent=2)+'\n')
