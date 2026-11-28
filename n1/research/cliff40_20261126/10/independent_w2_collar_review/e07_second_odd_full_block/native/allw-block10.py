from pathlib import Path
from hashlib import sha256
import json
old=Path('allw-block11.py')
assert sha256(old.read_bytes()).hexdigest()=='77ea914a291d65ce40731f324b9e28c8fb4a42e07f684a6da206201e16296d28'
txt=old.read_text();stop=txt.index('design=json.loads')
exec(compile(txt[:stop],str(old),'exec'),globals())
design=json.loads(Path('allw-condition.json').read_text())
tail=next(v for v in design['blocks'] if v['c_parity']==1 and v['axis_parity']==0)
train=tail['selected_nodes_den16'];assert len(train)==44
bank={tuple(a['point_numerators_den16']):a for a in [json.loads(r) for r in Path('allw-bank.jsonl').read_text().splitlines()]}
assert len(bank)==8 and set(bank).issubset(map(tuple,train))
p11=Path('allw-block11.jsonl')
assert sha256(p11.read_bytes()).hexdigest()=='517e3707184c3fac5961e2f644cb2be5c84d833c66ec979d0317dd84e38f5574'
old11={tuple(r['native_pos_den16']):r for r in [json.loads(y) for y in p11.read_text().splitlines()]}
old70=Path('verified.json')
assert sha256(old70.read_bytes()).hexdigest()=='ec0c6a0e2663a1b9163f2c2b1f311190831007cbefd66dbfa3d671acea72f681'
V=json.loads(old70.read_text());data70=[D(F(a),F(b)) for a,b in V['certificate']['intervals']]
from check import B as B70, E as E70
coef70=[sum((D(x)*y for x,y in zip(rr,data70)),D(0)) for rr in B70]
fitting=[(F(0),F(1)),(F(3,5),F(4,5)),(F(1),F(0))]
checking=[(F(7,25),F(24,25)),(F(-8,17),F(15,17))]
assert all(z*z+t*t==1 for z,t in fitting+checking)
def ccoord(pos):
 x,a,y,b,d0=map(lambda z:F(z,16),pos)
 c2=(1-x*x-a*a)*(1-y*y-b*b)-d0*d0;assert c2>0
 A=iv.sqrt(ivf(c2))
 return x,a,y,b,D(exact(A.a),exact(A.b))
def pole70(pos):
 x,a,y,b,cc=ccoord(pos)
 a0=[]
 for sign in [1,-1]:
  u=D(a*b)+D(sign)*cc
  U=[D(1)]
  for j in range(4):U.append(U[-1]*u)
  a0.append(sum((D(x**i*y**j)*U[k]*coef for coef,(i,j,k) in zip(coef70,E70)),D(0)))
 return (a0[0]+D(-1)*a0[1]).div(D(2)*cc)
def rawproject(v,pos):
 rr=[[tuple(F(c) for c in b) for b in z] for z in v]
 return project(rr,ccoord(pos)[-1],1,0)
def evalmark(pos,theta):
 z,t=theta;w=[ivf(z),ivf(t),I(0),I(0)]
 rawbranches=[]
 for u in [1,-1]:
  q,ss=sample_qs([pos[0],u*pos[1],pos[2],u*pos[3],u*pos[4]])
  rawbranches.append([branch(q,s,w) for s in ss])
 E=[[[str(a),str(b)] for a,b in u] for u in rawbranches]
 return project(rawbranches,ccoord(pos)[-1],1,0),E
def scan(pos,mode,idx):
 ret=[];ev=[];src=[];poles=fitting if mode=='train' else checking
 ref7=bank.get(tuple(pos));ref11=old11.get(tuple(pos))
 for z,t in poles:
  ident=[str(z),str(t)]
  if z==1:
   v=pole70(pos);source='exact_center_invariant_transport_from_physical70';rawbr=None
   if ref7:
    vv=ref7['by_angle_projected_c_axis_interval'][ref7['w_nodes'].index(ident)][1][0]
    assert max(v.l,F(vv[0]))<=min(v.h,F(vv[1]))
  elif ref7 and ident in ref7['w_nodes']:
   j=ref7['w_nodes'].index(ident);d0=ref7['by_angle_projected_c_axis_interval'][j][1][0]
   rawbr=ref7['by_angle_raw_branch_dyadic_center_radius'][j]
   v=D(F(d0[0]),F(d0[1]));source='old_native_two_angle_bank_actual_branches'
  elif ref11 and ident in ref11['angles']:
   j=ref11['angles'].index(ident);rawbr=ref11['native_raw_physical_branch_dyadics'][j]
   v=rawproject(rawbr,pos);source='old_block11_shared_real_branches_new_projection'
  else:
   v,rawbr=evalmark(pos,(z,t));source='native_new_48_port_verified'
  ret.append(serialize(v));ev.append(rawbr);src.append(source)
 print(json.dumps(dict(kind=mode,index=idx,native_pos_den16=pos,projected_c_odd_axis_even=ret,native_raw_physical_branch_dyadics=ev,
  source_type=src,angles=[[str(z),str(t)] for z,t in poles],actual_original_ref='N6_m-1/5184_AP_odd_screw_beta8_r_tilt32_shared_Wilson')),flush=True)
for j,pos in enumerate(train):scan(pos,'train',j)
held=[]
for p in nodes0:
 if p not in train and all(p[k] for k in [1,3,4]):held.append(p)
 if len(held)==8:break
assert len(held)==8
for j,pos in enumerate(held):scan(pos,'holdout',j)
