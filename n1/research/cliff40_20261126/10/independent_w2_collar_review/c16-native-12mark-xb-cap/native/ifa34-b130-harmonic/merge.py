import sys;sys.set_int_max_str_digits(100000)
import contextlib,io,json
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
zfile=Path('ifa34-b130-harmonic/joint-receipt.json'); zr=json.loads(zfile.read_text()); p=Path('ifa34-b130-first/check.py');P={'__file__':str(p)}
with contextlib.redirect_stdout(io.StringIO()):exec(p.read_text(),P)
g=P['g']; E=P['E']; A=dict(P['A']);j=P['j'];nxt=(5,6,3,3)
oldprim=P['newp'];own=g['groups']['B'];co=g['co'];nb=g['nb']
previous=P['owners']
all_inc={f:(set(V),m)for f,V,m in own if j in V};additions={f:(V,m)for f,(V,m) in all_inc.items()if f not in previous}
assert len(all_inc)==8 and len(additions)==7 and not any(m for V,m in additions.values())
prevfree=g['allcent']|g['mid']|g['p7']|{g['yy'],P['p'],E['newq']}
newtouch=set().union(*(V for V,m in additions.values()))
assert newtouch=={j,nxt} and not (newtouch & prevfree)
assert set(all_inc)&set(previous)=={('even',(5,4,2,3))}
A[nxt]=(Q(5,13),0,0,Q(12,13))
D=lambda x:(Q(x),Q(x))
F=g['F']; mul=g['m']; add=g['a']; scale=g['scalar']; exp0=g['exp0'];pair=E['pair']
pack=[D(1)]+[D(0)]*5
atom=set()
shared=('even',(5,6,2,3))
assert shared in additions
for (z,t),(V,m) in sorted(additions.items()):
 if (z,t)==shared:continue
 if z=='even':
  assert all(co(t,w)==(1,0) for w in V)
  assert all(co(t,w)[1]==0 for w in nb(t))
  b=sum(co(t,w)[0]for w in nb(t)if w not in V)
  h=tuple(sum(A[w][i]for w in V)+(b if i==0 else 0)for i in range(4))
  u=sum(v*v for v in h);Z,K=F(u),scale(F(u,1),2*u)
  atom|={tuple(sorted((t,w)))for w in nb(t)}
 else:
  assert V=={j} and co(*t)==(1,0);u=A[j][0]
  Z=exp0(u);K=scale(Z,u)
  atom.add(t)
 pack=pair(pack,[Z,K]+[D(0)]*4)
zz=tuple(zr['next_fully_haar'])
vv=tuple(zr['second_fully_haar'])
ww=tuple(zr["third_fully_haar"]); ours={zz,vv,ww,(4,7,4,4),(3,7,4,5),(3,6,5,5)}
zown={f for f,V,m in own if set(V)&ours}
assert zown&set(additions)=={shared} and not(zown&set(previous))
for t0,v0 in sorted(zown):
 if t0=='bond':atom.add(v0)
 else:atom|={tuple(sorted((v0,w)))for w in nb(v0)}
pack=pair(pack,[tuple(map(Q,z))for z in zr['raw_exact']])
assert atom.isdisjoint(oldprim)
allprim=atom|oldprim;N=len(allprim);degree=sum(j in t for t in allprim);M=sum(bool(co(*t)[1])for t in allprim)
assert degree==8 and M==12 and not any(j in t and co(*t)[1] for t in allprim)
out=[]
for index in [3,4,5,10,16]:
 it=P['out'][index]
 assert it['passes']
 # For frozen j, full z Haar block multiplied once, contributes its own mixed log jet.
 # Remaining joint cap transport uses all nine marks with a common denominator.
 base=pair([tuple(map(Q,z))for z in it['raw']],pack)
 a0,d0,_=g['log'](base);am,dm=[max(map(abs,z))for z in [a0,d0]]
 if am>M: am=Q(M)
 std=M+(M+am)**2/2
 for t in [550,800,1200,1600]:
  r=Q(1,t);u=degree*r*r/2;v=Q(degree**2,3)*r*r+u*u
  x=u+v/(2*(1-degree*r));y=u+v/(1-degree*r)
  rho=2*x/(1-x);eps=y/(1-x)
  dt=M*rho+M*N*(rho+rho*rho)+M*eps
  U=M+M*M;Uk=M+2*M*M
  cost=(Uk+2*am*M)*rho+N*std*(rho+rho*rho)+std*(1+rho)*eps+2*M*rho*(dm+dt)
  upper=Q(it['bound_exact'])+cost
  pad=[x,N*x+y,M*x,M*((N+1)*x+y),U*x,(N*U+Uk)*x+U*y]
  raw=[(z[0]-e*base[0][1],z[1]+e*base[0][1])for z,e in zip(base,pad)]
  assert raw[0][0]>0
  out.append(dict(prior_index=index,prior_radii=it['prior_radii']+[it['p1']],j_radius=str(r),J_upper=float(upper),J_upper_exact=str(upper),passes=upper<0,cost=float(cost),all_six_raw=[list(map(str,z))for z in raw]))
assert any(z['passes']for z in out) and any(not z['passes']for z in out)
print(json.dumps(dict(released=j,centre=list(map(str,A[j])),held_xB=P['x'],next_held=dict(where=nxt,pose=list(map(str,A[nxt]))),new_factors=sorted(set(additions)|zown),full_Haar_z=zz,full_Haar_v=vv,full_Haar_w=ww,previous_xB_held=True,full_z_source_sha=sha256(zfile.read_bytes()).hexdigest(),old_right_factor=sorted(set(all_inc)&set(previous)),new_primitives=len(atom),total_primitives=N,total_factors=124+len(previous)+len(set(additions)|zown),degree=degree,marks=M,normalization='single physical partition with ten native cap masses factored out of all six slots',results=out,base_sha=sha256(p.read_bytes()).hexdigest()),indent=2))
