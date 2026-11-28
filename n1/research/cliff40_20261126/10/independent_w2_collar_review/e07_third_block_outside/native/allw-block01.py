from pathlib import Path
from hashlib import sha256
import json
old=Path('allw-block11.py')
assert sha256(old.read_bytes()).hexdigest()=='77ea914a291d65ce40731f324b9e28c8fb4a42e07f684a6da206201e16296d28'
txt=old.read_text();stop=txt.rindex('\ndesign=json.loads')
exec(compile(txt[:stop],str(old),'exec'),globals())
design=json.loads(Path('allw-condition.json').read_text())
tail=next(v for v in design['blocks'] if v['c_parity']==0 and v['axis_parity']==1)
train=tail['selected_nodes_den16'];assert len(train)==98
table={}
fitted=[(F(3,5),F(4,5)),(F(5,13),F(12,13))]
checking=[(F(7,25),F(24,25)),(F(-8,17),F(15,17))]
for file,pin in [('allw-bank.jsonl','dedac4073d3d759760a4716e21820e0153336618660f443c5a5d3f33aece3d49'),('allw-block11.jsonl','517e3707184c3fac5961e2f644cb2be5c84d833c66ec979d0317dd84e38f5574'),('allw-block10.jsonl','d1e45961051f45fb7fad400396cc68e52d5ebc152f8d43a112b61d6289dd9d20')]:
 p=Path(file);assert sha256(p.read_bytes()).hexdigest()==pin
 for r in [json.loads(x) for x in p.read_text().splitlines()]:
  pos=r.get('native_pos_den16',r.get('point_numerators_den16'))
  a=r.get('angles',r.get('w_nodes'))
  br=r.get('native_raw_physical_branch_dyadics',r.get('by_angle_raw_branch_dyadic_center_radius'))
  for k,b0 in zip(a,br):
   if b0 is not None:table.setdefault((tuple(pos),tuple(k)),(file,b0))
assert all(z*z+t*t==1 for z,t in fitted+checking)
def rawproject(v):
 rr=[[tuple(F(c) for c in b) for b in z] for z in v]
 return project(rr,D(1),0,1)
def evalmark(pos,theta):
 z,t=theta;w=[ivf(z),ivf(t),I(0),I(0)]
 rawbranches=[]
 for u in [1,-1]:
  q,ss=sample_qs([pos[0],u*pos[1],pos[2],u*pos[3],u*pos[4]])
  rawbranches.append([branch(q,s,w) for s in ss])
 E=[[[str(a),str(b)] for a,b in u] for u in rawbranches]
 return project(rawbranches,D(1),0,1),E
def scan(pos,mode,idx):
 y=[];ev=[];src=[]
 angles=fitted if mode=='train' else checking
 for z,t in angles:
  key=(tuple(pos),(str(z),str(t)))
  if key in table and mode=='train':
   file,rb=table[key];v=rawproject(rb);source='previous_actual_branch_'+file
  else:v,rb=evalmark(pos,(z,t));source='native_new_48_port_verified'
  y.append(serialize(v));ev.append(rb);src.append(source)
 print(json.dumps(dict(kind=mode,index=idx,native_pos_den16=pos,projected_c_even_axis_odd=y,native_raw_physical_branch_dyadics=ev,
  source_type=src,angles=[[str(z),str(t)] for z,t in angles],actual_original_ref='N6_m-1/5184_AP_odd_screw_beta8_r_tilt32_shared_Wilson')),flush=True)
for j,pos in enumerate(train):scan(pos,'train',j)
held=[]
for p in nodes0:
 if p not in train and all(p[k] for k in [1,3,4]) and all((tuple(p),(str(z),str(t))) not in table for z,t in checking):held.append(p)
 if len(held)==10:break
assert len(held)==10
for j,pos in enumerate(held):scan(pos,'holdout',j)
