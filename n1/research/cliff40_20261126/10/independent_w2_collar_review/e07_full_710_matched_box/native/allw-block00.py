from pathlib import Path
from hashlib import sha256
import json
src=Path('allw-block01.py')
assert sha256(src.read_bytes()).hexdigest()=='8e3d212f3252fb8b02d6382163fb4c3bf3d65cb24422d0395edf447589c28ef8'
txt=src.read_text(); stop=txt.rindex('\ndesign=json.loads')
exec(compile(txt[:stop],str(src),'exec'),globals())
design=json.loads(Path('allw-condition.json').read_text())
tail=next(v for v in design['blocks'] if v['c_parity']==v['axis_parity']==0)
train=tail['selected_nodes_den16'];assert len(train)==98 and train==nodes0
table={}
fitted=[(F(0),F(1)),(F(3,5),F(4,5)),(F(1),F(0))]
checking=[(F(7,25),F(24,25)),(F(-8,17),F(15,17))]
for file,pin in [('allw-bank.jsonl','dedac4073d3d759760a4716e21820e0153336618660f443c5a5d3f33aece3d49'),('allw-block11.jsonl','517e3707184c3fac5961e2f644cb2be5c84d833c66ec979d0317dd84e38f5574'),('allw-block10.jsonl','d1e45961051f45fb7fad400396cc68e52d5ebc152f8d43a112b61d6289dd9d20'),('allw-block01.jsonl','a4066442d00e02c5727cdf9ef58fa9c94033916bec408cbdc07b07ad15f729d0')]:
 pp=Path(file);assert sha256(pp.read_bytes()).hexdigest()==pin
 for r in [json.loads(x) for x in pp.read_text().splitlines()]:
  pos=r.get('native_pos_den16',r.get('point_numerators_den16'))
  a=r.get('angles',r.get('w_nodes'))
  br=r.get('native_raw_physical_branch_dyadics',r.get('by_angle_raw_branch_dyadic_center_radius'))
  for k,b0 in zip(a,br):
   if b0 is not None:table.setdefault((tuple(pos),tuple(k)),(file,b0))
assert all(z*z+t*t==1 for z,t in fitted+checking)
mid=Path('middle-cert-nodes.jsonl')
assert sha256(mid.read_bytes()).hexdigest()=='273195e4748f18e6bf25aa92f1f9f0cdc577df534bd86e00ba90dfb0c820f838'
Mmid=[json.loads(l) for l in mid.read_text().splitlines()]
assert [m['index'] for m in Mmid]==list(range(98))
old70=Path('verified.json')
assert sha256(old70.read_bytes()).hexdigest()=='ec0c6a0e2663a1b9163f2c2b1f311190831007cbefd66dbfa3d671acea72f681'
V=json.loads(old70.read_text());data70=[D(F(a),F(b)) for a,b in V['certificate']['intervals']]
from check import B as B70,E as E70
coef70=[sum((D(x)*y for x,y in zip(rr,data70)),D(0)) for rr in B70]
def pole70(pos):
 x,a,y,b,d0=map(lambda z:F(z,16),pos)
 c2=(1-x*x-a*a)*(1-y*y-b*b)-d0*d0; assert c2>0
 A=iv.sqrt(ivf(c2)); cc=D(exact(A.a),exact(A.b))
 a0=[]
 for sign in [1,-1]:
  u=D(a*b)+D(sign)*cc
  U=[D(1)]
  for j in range(4):U.append(U[-1]*u)
  a0.append(sum((D(x**i*y**j)*U[k]*co for co,(i,j,k) in zip(coef70,E70)),D(0)))
 return (a0[0]+a0[1])*D(F(1,2))
def refl(v):
 rr=[[tuple(F(c) for c in b) for b in z] for z in v]
 return project(rr,D(1),0,0)
def evalmark(pos,theta):
 z,t=theta;w=[ivf(z),ivf(t),I(0),I(0)]
 rawbranches=[]
 for u in [1,-1]:
  q,ss=sample_qs([pos[0],u*pos[1],pos[2],u*pos[3],u*pos[4]])
  rawbranches.append([branch(q,s,w) for s in ss])
 E=[[[str(a),str(b)] for a,b in row] for row in rawbranches]
 return project(rawbranches,D(1),0,0),E
def scan(pos,mode,idx):
 y=[];ev=[];src=[]
 angles=fitted if mode=='train' else checking
 for z,t in angles:
  key=(tuple(pos),(str(z),str(t)))
  if mode=='train' and z==0:
   mm=Mmid[idx]; c,e=F(mm['raw_dyadic_center']),F(mm['error_dyadic'])
   v=D(c-e,c+e);rb=None;source='exact_axis_even_from_raw_98_midpoint_certificate'
  elif mode=='train' and z==1:
   v=pole70(pos);rb=None;source='exact_full_centre_invariant_transport_from_physical70'
  elif key in table and mode=='train':
   file,rb=table[key];v=refl(rb);source='previous_actual_branch_'+file
  else:v,rb=evalmark(pos,(z,t));source='native_new_48_port_verified'
  if key in table and mode=='train' and z in (0,1):
   compare=refl(table[key][1]);assert max(v.l,compare.l)<=min(v.h,compare.h)
  y.append(serialize(v));ev.append(rb);src.append(source)
 print(json.dumps(dict(kind=mode,index=idx,native_pos_den16=pos,projected_c_even_axis_even=y,native_raw_physical_branch_dyadics=ev,
  source_type=src,angles=[[str(z),str(t)] for z,t in angles],actual_original_ref='N6_m-1/5184_AP_odd_screw_beta8_r_tilt32_shared_Wilson')),flush=True)
for j,pos in enumerate(train):scan(pos,'train',j)
pool=sorted({tuple(p) for e in design['blocks'] if e is not tail for p in e['selected_nodes_den16']})
held=[]
for p in pool:
 if list(p) not in train and all(p[k] for k in [1,3,4]) and all((tuple(p),(str(z),str(t))) not in table for z,t in checking):held.append(list(p))
 if len(held)==10:break
assert len(held)==10
for j,pos in enumerate(held):scan(pos,'holdout',j)
