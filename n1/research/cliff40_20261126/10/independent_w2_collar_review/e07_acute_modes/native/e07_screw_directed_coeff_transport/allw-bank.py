from pathlib import Path
from hashlib import sha256
import json
p=Path('middle-cert-nodes.py')
assert sha256(p.read_bytes()).hexdigest()=='aaea11973ee556bc0eda72c54aeaab0ea039db1db75e00d719e5da4bbacb6578'
txt=p.read_text()
stop=txt.index("d=json.loads(Path('middle-reduction.json')")
exec(compile(txt[:stop],str(p),'exec'),globals())
design=Path('middle-reduction.json')
assert sha256(design.read_bytes()).hexdigest()==Path('middle-reduction.pinned.sha256').read_text().strip()
nodes0=json.loads(design.read_text())['nodes_int']
old=[json.loads(x) for x in Path('middle-cert-nodes.jsonl').read_text().splitlines()]
angle=[(F(0),F(1)),(F(3,5),F(4,5)),(F(5,13),F(12,13)),(F(1),F(0)),(F(7,25),F(24,25))]
assert all(a*a+b*b==1 for a,b in angle)
def branch(q,s,w):
 v=[]
 d0,d1,dw=delta(q),delta(s),delta(w)
 for r,dr,(ww,we) in rr0:
  z,e,_,_=cert(q,s,r,w,d0,d1,dr,dw)
  # Original weight /24 averages two c mirrors; this record is ONE physical branch.
  a=2*float(ww.real);er=2*we
  v.append((a*z,inflate(abs(a)*e+er*(abs(z)+e)+2.**-50*abs(a*z))))
 mid=float(np.sum([m for m,e in v]))
 err=float(inflate(sum(e for m,e in v)+2.**-43*sum(abs(m) for m,e in v)))
 return F(mid),F(err)
from check import I as D
def d(row):
 return D(row[0]-row[1],row[0]+row[1])
def split(y):
 P=d(y[0]);M=d(y[1])
 return (P+M)*D(F(1,2)),(P+M*D(-1))*D(F(1,2))
def project(branches,cabs,esign,vsign):
 res=D(0)
 for k in range(2):
  for j in range(2):
   res=res+d(branches[k][j])*D(F((-1)**(k*vsign+j*esign),4))
 return res.div(cabs) if esign else res
def Lagrange(data,zips,t):
 out=D(0)
 for k,z in enumerate(zips):
  r=F(1)
  for j,x in enumerate(zips):
   if j!=k:r*= (t-x)/(z-x)
  out=out+D(r)*data[k]
 return out
serialize=lambda o:[str(o.l),str(o.h)]
for idx in [0,1,2,3,4,7,9,10]:
 X=nodes0[idx];x,a,y,b,dd=[F(k,16) for k in X]
 c2=(1-x*x-a*a)*(1-y*y-b*b)-dd*dd
 assert c2>0
 CI=iv.sqrt(ivf(c2));cabs=D(exact(CI.a),exact(CI.b))
 measures=[];evidence=[]
 for z,t in angle:
  w=[ivf(z),ivf(t),I(0),I(0)]
  branches=[]
  for u in [1,-1]:
   q,ss=sample_qs([X[0],u*X[1],X[2],u*X[3],u*X[4]])
   branches.append([branch(q,s,w) for s in ss])
  evidence.append([[[str(a),str(b)] for a,b in u] for u in branches])
  measures.append([[project(branches,cabs,e,v) for v in range(2)] for e in range(2)])
 # Independent full midpoint means: OLD node records only c-even, projected axis-even.
 om=F(old[idx]['raw_dyadic_center']); oe=F(old[idx]['error_dyadic'])
 assert max(measures[0][0][0].l,om-oe)<=min(measures[0][0][0].h,om+oe)
 assert all(o[1].l<=0<=o[1].h for y in [measures[0],measures[3]] for o in y)
 out=[]
 for e in range(2):
  z,t=angle[-1]
  zz=[F(0),F(9,25),F(1)]
  evenpred=Lagrange([measures[j][e][0] for j in [0,1,3]],zz,z*z)
  nz=[a[0]**2 for a in angle[1:3]]
  oddpred=Lagrange([measures[j][e][1]*D(1/(angle[j][0]*angle[j][1])) for j in [1,2]],nz,z*z)*D(z*t)
  for s0,s1 in zip([evenpred,oddpred],measures[-1][e]):
   assert max(s0.l,s1.l)<=min(s0.h,s1.h),('heldout branch fails',idx,e)
  out.append([serialize(evenpred),serialize(oddpred)])
 print(json.dumps(dict(status='DIRECTED_PHYSICAL_W_MARK_BRANCH_BANK',index=idx,point_numerators_den16=X,w_nodes=[[str(a),str(b)] for a,b in angle],
  by_angle_raw_branch_dyadic_center_radius=evidence,by_angle_projected_c_axis_interval=[[[serialize(v) for v in e] for e in a] for a in measures],
  heldout_predicted_projected_interval=out,r_cubature='exact tilt 32 angular / positive radial branch parity',original_lattice='N6_beta8_AP_screw_m_-1/5184')),flush=True)
