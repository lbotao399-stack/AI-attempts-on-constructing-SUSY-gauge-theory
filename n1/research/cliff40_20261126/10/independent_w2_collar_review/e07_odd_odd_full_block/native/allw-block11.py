from pathlib import Path
from hashlib import sha256
import json
ss=Path('allw-bank.py')
assert sha256(ss.read_bytes()).hexdigest()=='d790d588d4e4142b82840cc85df67ca7b234d988ef70ef747f4eaa2f750d6c23'
txt=ss.read_text()
stop=txt.index('for idx in [0,1,2,3,4,7,9,10]:')
exec(compile(txt[:stop],str(ss),'exec'),globals())
assert sha256(Path('allw-condition.json').read_bytes()).hexdigest()=='02c524f6e12b0c946729cc2566e5d9a754fb46403eb8c9f44ccaa31d600cdb10'
assert sha256(Path('allw-bank.jsonl').read_bytes()).hexdigest()=='dedac4073d3d759760a4716e21820e0153336618660f443c5a5d3f33aece3d49'
design=json.loads(Path('allw-condition.json').read_text())
b=[v for v in design['blocks'] if v['c_parity']==v['axis_parity']==1][0]
train=b['selected_nodes_den16'];assert len(train)==44
bank={tuple(a['point_numerators_den16']):a for a in [json.loads(r) for r in Path('allw-bank.jsonl').read_text().splitlines()]}
assert len(bank)==8 and set(bank).issubset(map(tuple,train))
fitting=[(F(3,5),F(4,5)),(F(5,13),F(12,13))]
checking=[(F(7,25),F(24,25)),(F(-8,17),F(15,17))]
assert all(z*z+t*t==1 for z,t in fitting+checking)
def evalmark(pos,theta):
 z,t=theta
 w=[ivf(z),ivf(t),I(0),I(0)]
 rawbranches=[]
 for u in [1,-1]:
  q,ss=sample_qs([pos[0],u*pos[1],pos[2],u*pos[3],u*pos[4]])
  rawbranches.append([branch(q,s,w) for s in ss])
 x,a,y,b,d0=map(lambda z:F(z,16),pos)
 c2=(1-x*x-a*a)*(1-y*y-b*b)-d0*d0;assert c2>0
 A=iv.sqrt(ivf(c2))
 cc=D(exact(A.a),exact(A.b))
 O=project(rawbranches,cc,1,1)
 return serialize(O),[[[str(a),str(b)] for a,b in u] for u in rawbranches]
def scan(pos,mode,idx):
 poles=fitting if mode=='train' else checking
 ret=[];arr=[]
 reused=bank.get(tuple(pos)) if mode=='train' else None
 for z,t in poles:
  if reused:
   j=reused['w_nodes'].index([str(z),str(t)])
   ret.append(reused['by_angle_projected_c_axis_interval'][j][1][1])
   arr.append(reused['by_angle_raw_branch_dyadic_center_radius'][j])
  else:
   A,B=evalmark(pos,(z,t));ret.append(A);arr.append(B)
 print(json.dumps(dict(kind=mode,index=idx,native_pos_den16=pos,projected_c_odd_axis_odd=ret,native_raw_physical_branch_dyadics=arr,
  midpoint_reference_reused=bool(reused),angles=[[str(z),str(t)] for z,t in poles],
  actual_original_ref='N6_m-1/5184_AP_odd_screw_beta8_r_tilt32_shared_Wilson')),flush=True)
for j,pos in enumerate(train):scan(pos,'train',j)
# Fixed before evaluation: first 8 unused original dyadic points with all three reflection-sensitive coordinates nonzero.
held=[]
for p in nodes0:
 if p not in train and all(p[k] for k in [1,3,4]):held.append(p)
 if len(held)==8:break
assert len(held)==8
for j,pos in enumerate(held):scan(pos,'holdout',j)
