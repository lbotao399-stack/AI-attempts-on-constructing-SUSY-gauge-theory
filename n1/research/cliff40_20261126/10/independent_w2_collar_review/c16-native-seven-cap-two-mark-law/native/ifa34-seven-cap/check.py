import sys;sys.set_int_max_str_digits(100000)
import contextlib,io,json
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
p=Path('ifa34-p1q-caps/check.py');P={'__file__':str(p)}
with contextlib.redirect_stdout(io.StringIO()):exec(p.read_text(),P)
g=P['gg']; E=P['qenv']; A=dict(E['A'])
y=(5,2,5,3);factors=P['factors'];prim=P['prims'];own=g['facA'];co=g['co'];nb=g['nb']
free=g['allcent']|g['mid']|g['p7']|{g['yy'],E['p'],E['newq']}
roster={z for z,S in own.items() if y in S};new=roster-factors
assert y not in free and len(roster)==8 and len(new)==6
touch=set().union(*(own[z]for z in new))
assert not touch&free
external=set().union(*(own[z]for z in factors))-free
fixed_new=touch-set(A)
for i,w in enumerate(sorted(fixed_new)): A[w]=g['vv'][(i+1)%3]
assert all(sum(v*v for v in A[w])==1 for w in touch)
atom=set(); F=g['F']; scale=g['scalar'];mul=g['m'];add=g['a']; exp0=g['exp0']; Z=(Q(1),Q(1)); K=(Q(0),Q(0))
for typ,v in sorted(new):
 V=own[typ,v]
 if typ=='bond':
  assert co(*v)==(1,0) and len(V)==1
  atom.add(v);lam=A[y][0];z=exp0(lam);k=scale(z,lam)
 else:
  assert all(not co(v,w)[1] for w in nb(v)); assert all(co(v,w)==(1,0) for w in V)
  atom|={tuple(sorted((v,w)))for w in nb(v)}
  h=[sum(A[w][i]for w in V)+(sum(co(v,w)[0] for w in nb(v) if w not in V) if i==0 else 0) for i in range(4)]
  u=sum(x*x for x in h); z=F(u);k=scale(F(u,1),2*u)
 Z,K=mul(Z,z),add(mul(K,z),mul(Z,k))
assert atom.isdisjoint(prim)
N=len(prim|atom)
assert sum(y in e for e in prim|atom)==8
assert all(y not in e for e in prim|atom if co(*e)[1])
assert len([e for e in prim|atom if co(*e)[1]])==2
fixed_base=E['pair']
out=[]
for a,b in [(0,2),(0,3),(2,1),(3,3)]:
 it=P['result'][a]['runs'][b]
 old=[tuple(map(Q,x))for x in it['joint_raw_exact']]
 base=fixed_base(old,[Z,K]+[(Q(0),Q(0))]*4)
 A0,D0,_=g['log'](base);am,dm=[max(map(abs,z))for z in [A0,D0]]
 for t in [400,500,650,850,1000]:
  r=Q(1,t);b0=8*r;u=4*r*r;v=Q(64,3)*r*r+u*u
  ee=u+v/(2*(1-b0));ek=u+v/(1-b0)
  rho=2*ee/(1-ee);eps=ek/(1-ee)
  deltaD=2*rho+2*N*(rho+rho*rho)+2*eps
  cost=(10+4*am)*rho+10*N*(rho+rho*rho)+10*(1+rho)*eps+4*rho*(dm+deltaD)
  zr=base[0][1]
  pad=[ee,N*ee+ek,2*ee,2*((N+1)*ee+ek),6*ee,(6*N+10)*ee+6*ek]
  data=[(z[0]-w*zr,z[1]+w*zr)for z,w in zip(base,pad)]
  assert data[0][0]>0
  Ju=Q(it['J_exact'])+cost
  out.append(dict(prior_case=a,p1=it['p1_radius'],release_radius=str(r),J_upper=float(Ju),J_bound_exact=str(Ju),passes=Ju<0,raw=[list(map(str,x))for x in data]))
assert any(x['passes'] for x in out) and any(not x['passes'] for x in out)
print(json.dumps(dict(released=y,centre=list(map(str,A[y])),new_factors=sorted(new),existing_incidence=sorted(roster&factors),all_factor_count=len(factors|new),new_primitive_count=len(atom),all_primitive_count=N,new_context={str(w):list(map(str,A[w]))for w in sorted(touch-{y})},no_old_free_nodes_in_new_factor=True,source_mark_count=2,scale='remove ten original native Haar cap masses',source_sha=sha256(p.read_bytes()).hexdigest(),results=out),indent=2))
