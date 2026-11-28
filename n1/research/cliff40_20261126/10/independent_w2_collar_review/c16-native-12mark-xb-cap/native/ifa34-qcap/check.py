import sys; sys.set_int_max_str_digits(100000)

from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import contextlib,io,json
basefile=Path('ifa34-xc-p2v-corner/check.py')
g={'__file__':str(basefile)}
with contextlib.redirect_stdout(io.StringIO()):exec(basefile.read_text(),g)
A=g['A']; F=g['F']; mul=g['m']; add=g['a']; scale=g['scalar']; cof=g['co']; nb=g['nb']; own=g['facA']
I=lambda x:(Q(x),Q(x))
p=(5,3,4,3); newq=(6,3,4,4)
new=[('even',(5,2,4,3)),('even',(5,3,4,4))]
assert {z for z,T in own.items() if p in T}-(g['Jf']|g['nf'])==set(new)
assert set().union(*(own[z] for z in new))=={p,newq,(5,2,5,3)}
assert not (set().union(*(own[z] for z in new)) & (g['allcent']|g['mid']|g['p7']|{g['yy']}))
assert newq not in A
A[newq]=(Q(5,13),Q(12,13),0,0)
extra={z for z,T in own.items() if newq in T}-set(new)
assert len(extra)==7 and extra.isdisjoint(g['Jf']|g['nf'])
assert not (set().union(*(own[z] for z in extra)) & (g['allcent']|g['mid']|g['p7']|{g['yy']}))
touched=set().union(*(own[z] for z in extra|set(new)))
A[(7,3,4,5)]=(Q(3,5),0,Q(12,25),Q(16,25))
assert touched=={p,newq,(5,2,5,3),(7,3,4,5)}
newprim=set()
for typ,v in extra|set(new):
 if typ=='bond':newprim.add(v)
 else:newprim|={tuple(sorted((v,w)))for w in nb(v)}
assert len(newprim)==44 and sum(newq in e for e in newprim)==8
native_marks=[e for e in newprim if cof(*e)[1]]
assert len(native_marks)==1 and newq not in native_marks[0]
def mkj(u):
 J=[(Q(0),Q(0)) for i in range(6)];J[0]=F(u)
 J[1]=scale(F(u,1),2*u);return J
def pair(A,B):
 Z,K,S,M,U,T=A;z,k,s,m,u,t=B
 def su(*a):return __import__('functools').reduce(add,a)
 return [mul(Z,z),add(mul(Z,k),mul(K,z)),add(mul(Z,s),mul(S,z)),
 su(mul(Z,m),mul(K,s),mul(S,k),mul(M,z)),
 su(mul(Z,u),scale(mul(S,s),2),mul(U,z)),
 su(mul(Z,t),mul(K,u),scale(mul(M,s),2),scale(mul(S,m),2),mul(U,k),mul(T,z))]
block=[]
for z in sorted(set(new)|extra):
 typ,v=z;dyn=own[z]
 if typ=='bond':
  assert dyn=={newq} and cof(*v)==(1,0)
  xyz=A[newq][0];w=g['exp0'](xyz)
  block.append([w,scale(w,xyz),I(0),I(0),I(0),I(0)])
  continue
 static=[cof(v,w)for w in nb(v) if w not in dyn]
 assert all(t[0]==1 for t in static)
 angles=[t[1] for t in static if t[1]]
 assert angles in ([],[-1])
 h=tuple(sum(A[w][i]for w in dyn)+(len(static)if i==0 else 0)for i in range(4))
 u=sum(w*w for w in h);J=mkj(u)
 if angles:
  hs=-2*h[1];hss=2-2*h[0]
  J[2]=scale(F(u,1),hs)
  J[3]=scale(add(F(u,1),scale(F(u,2),u)),2*hs)
  J[4]=add(scale(F(u,2),hs**2),scale(F(u,1),hss))
  J[5]=add(scale(add(scale(F(u,2),2),scale(F(u,3),u)),2*hs**2),scale(add(F(u,1),scale(F(u,2),u)),2*hss))
  assert J[4][1]<0
 block.append(J)
newraw=__import__("functools").reduce(pair,block)
AJ,DJ,dJ=g['log'](newraw)
assert dJ[1]<0 and newraw[2][1]<0
assert g["run"][0]["joint_native_raw"][2][1].startswith("-")
results=[]
for t in [35,40,45,50,60]:
 rr=Q(1,t); b=8*rr; u=4*rr**2; v=Q(64,3)*rr**2+u*u
 ee=u+v/(2*(1-b)); ek=u+v/(1-b)
 rho=ee/(1-ee); cv=Q(1154700539,10**9)*rho+rho*rho; eps=ek/(1-ee)
 am,dm=[max(map(abs,z)) for z in [AJ,DJ]]
 N=len(newprim); zr=newraw[0][1]
 cost=3*rho+2*N*cv+2*eps+2*rho*dm+2*(am+rho)*(rho+N*cv+eps)
 pad=[ee,N*ee+ek,ee,(N+1)*ee+ek,2*ee,(2*N+3)*ee+2*ek]
 qraw=[(z[0]-e*zr,z[1]+e*zr)for z,e in zip(newraw,pad)]
 assert qraw[0][0]>0
 out=[]
 for item in g['run']:
  raw=[tuple(map(Q,z)) for z in item['joint_native_raw']]
  J=pair(raw,qraw)
  bound=Q(item['true_joint_mixed_J_upper'])+dJ[1]+cost
  out.append({'radii':[item['radius'],item['extra_radius'],str(rr)],'raw_exact':[list(map(str,p))for p in J],'raw_approx':[list(map(float,p))for p in J],'new_mixed_upper_exact':str(bound),'new_mixed_upper_approx':float(bound),'passes':bound<0})
 results.append({'local_q_transport_cost':float(cost),'released_q_radius':str(rr),'merged':out})
assert results[3]['merged'][0]['passes']
print(json.dumps(dict(q=newq,centres={str(z):list(map(str,A[z])) for z in sorted(touched)},native_extra=sorted(extra),factors=sorted(set(new)|extra),marks=2,q_has_no_marked_endpoint=True,local_primitive_edges=len(newprim),total_primitive_edges=g['N']+len(newprim),common_raw_scale='original Haar divided by cap volumes (the previous seven and the q cap)',q_frozen_local_J_interval=list(map(float,dJ)),results=results,base_sha=sha256(basefile.read_bytes()).hexdigest()),indent=2))
