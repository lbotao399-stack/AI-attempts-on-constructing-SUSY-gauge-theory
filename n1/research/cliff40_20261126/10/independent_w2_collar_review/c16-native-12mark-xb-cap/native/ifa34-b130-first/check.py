import sys;sys.set_int_max_str_digits(100000)
import contextlib,io,json
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
path=Path('ifa34-qcap/check.py'); E={'__file__':str(path)}
with contextlib.redirect_stdout(io.StringIO()):exec(path.read_text(),E)
g=E['g'];p=E['p'];x=(5,4,3,3);j=(5,5,2,3)
owners={f:(set(V),mk)for f,V,mk in g['groups']['B'] if x in V}
assert len(owners)==8 and sum(mk for _,mk in owners.values())==5
assert set().union(*(V for V,mk in owners.values()))=={p,x,j}
assert len([f for f,(V,m)in owners.items() if p in V])==1
A={p:E['A'][p],x:(1,0,0,0),j:(Q(3,5),0,Q(4,5),0)}
co=g['co']; nb=g['nb']; add=g['a']; scale=g['scalar']; mul=g['m']; F=g['F']; exp0=g['exp0']; pair=E['pair']; I=lambda x:(Q(x),Q(x))
prim=set();Z=I(1);pack=[Z]+[I(0)]*5
for (f,u),(V,nm) in sorted(owners.items()):
 if f=='bond':
  prim.add(u)
  w,c=co(*u);assert V=={x} and w==1
  ls=Q(0); lss=-c*c
  b=exp0(1); J=[b,b,I(0),I(0),scale(b,lss),scale(b,2*lss)]
 else:
  prim|={tuple(sorted((u,v))) for v in nb(u)}
  cs=[co(u,v)for v in nb(u) if v not in V]
  assert all(co(u,v)==(1,0) for v in V)
  h=[sum(A[v][i]for v in V)+(sum(w for w,c in cs)if i==0 else 0)for i in range(4)]
  h1=sum(w*c for w,c in cs); h2=-sum(w*c*c for w,c in cs)
  a=sum(z*z for z in h); hs=2*h1*h[1];hss=2*h1*h1+2*h[0]*h2
  J=[F(a),scale(F(a,1),2*a),scale(F(a,1),hs),scale(add(F(a,1),scale(F(a,2),a)),2*hs),add(scale(F(a,2),hs*hs),scale(F(a,1),hss)),add(scale(add(scale(F(a,2),2),scale(F(a,3),a)),2*hs*hs),scale(add(F(a,1),scale(F(a,2),a)),2*hss))]
 pack=pair(pack,J)
oldp=g['prims']|E['newprim'];assert prim.isdisjoint(oldp)
newp=prim|oldp;N=len(newp);d=sum(p in t for t in newp);M=sum(bool(co(*t)[1])for t in newp)
assert all(abs(co(*edge)[1])<=1 for edge in newp)

assert d==4 and M==7 and not any(p in t and co(*t)[1] for t in newp)
# At frozen p1 factors have disjoint integrated variables and truly identical remaining p1.
B0,D0,J0=g['log'](pack)
out=[]
for qi,oldcase in [(3,0),(4,0),(4,3)]:
 b=E['results'][qi]['merged'][oldcase]
 old=[tuple(map(Q,z)) for z in b['raw_exact']]
 boot=pair(old,pack)
 a0,d0,_=g['log'](boot);ma,md=[max(map(abs,z))for z in [a0,d0]]
 for t in [120,180,240,360,600,850]:
  r=Q(1,t);u=d*r*r/2;v=Q(d*d,3)*r*r+u*u
  X=u+v/(2*(1-d*r));Y=u+v/(1-d*r)
  h=2*X/(1-X); thermal=Y/(1-X)
  U=M+M*M;Uk=M+2*M*M
  std=M+2*M*M
  Dt=M*h+M*N*(h+h*h)+M*thermal
  cost=(Uk+2*ma*M)*h+N*std*(h+h*h)+std*(1+h)*thermal+2*M*h*(md+Dt)
  UB=Q(b['new_mixed_upper_exact'])+J0[1]+cost
  pad=[X,N*X+Y,M*X,M*((N+1)*X+Y),U*X,(N*U+Uk)*X+U*Y]
  data=[(z[0]-w*boot[0][1],z[1]+w*boot[0][1])for z,w in zip(boot,pad)]
  assert data[0][0]>0
  out.append(dict(prior_radii=b['radii'],p1=str(r),bound_exact=str(UB),J_upper=float(UB),transport=float(cost),passes=UB<0,raw=[list(map(str,z))for z in data]))
assert any(z['passes'] for z in out) and any(not z['passes'] for z in out)
print(json.dumps(dict(B_contact=x,source_bridge=(5,3,3,3),centres={str(z):list(map(str,w))for z,w in A.items()},B_factors=sorted(owners),B_primitive_count=len(prim),total=N,marks=M,B_fixed_mixed_interval=list(map(float,J0)),new_p1_degree=d,scale='original common Haar divided by nine cap masses',results=out,base_sha=sha256(path.read_bytes()).hexdigest()),indent=2))
