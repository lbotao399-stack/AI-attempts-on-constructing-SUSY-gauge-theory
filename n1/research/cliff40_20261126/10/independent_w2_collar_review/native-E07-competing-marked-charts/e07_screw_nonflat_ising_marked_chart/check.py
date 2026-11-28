from fractions import Fraction as F
from itertools import product
from hashlib import sha256
from pathlib import Path
import argparse,json,subprocess,sys,tempfile
ap=argparse.ArgumentParser()
ap.add_argument('solver',type=Path);ap.add_argument('bulk',type=Path);ap.add_argument('regular',type=Path)
arg=ap.parse_args()
def check(p,s):
 b=p.read_bytes();assert sha256(b).hexdigest()==s;return b
check(arg.solver,'50684f6979ba456d703de862dd436e5d79c3355fd2c13113f0b92a743e39aed0')
bt=json.loads(check(arg.bulk,'c7b60af1d6a77a521299102cf0076a5622c4b547474a06b906689e083caa7f8c'))
re=json.loads(check(arg.regular,'1be0c6f8f8e95ef8a59efbf898d1ca586c2f9c3f7adabeb24a62512e57b75fd7'))
assert bt['exact_geometry']['seam_Ising_edges']==648 and re['actual_full_inverse_uniform_upper']==140
N=6; XX=list(product(range(N),repeat=3))
def move(p,d):return tuple((x+(i==d))%N for i,x in enumerate(p))
def mul(q,p):
 a,b,c,d=q;w,x,y,z=p
 return (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)
def inv(q):return (q[0],-q[1],-q[2],-q[3])
r=F(1,2**16);h=F(1,2**30);r0=h**4
c=(1-h*h)/(1+h*h);l=2*h/(1+h*h)
Fmag=4*c*c*l*l
U0=[(c,l,0,0),(c,0,l,0),(1,0,0,0)]
I=(1,0,0,0);qstar=(F(24,25),F(7,25),0,0);xa=(0,3,3)
assert sum(x*x for x in qstar)==1
de=((0,0,0),2)
J=[]; affected=[]
for x in XX:
 for d in range(3):
  y=move(x,d); Hx=qstar if x==xa else I; Hy=qstar if y==xa else I
  # Original screw seam (t=5,x)->(t=0,x+e1). U0 are spatially homogeneous at t0;
  # retaining actual reference lifts before changing closing center signs.
  s=mul(mul(Hx,U0[d]),inv(Hy))[0]
  J.append(8*s*(-1 if (x,d)==de else 1))
  affected.append(x==xa or y==xa)
assert len(J)==648 and J.count(-8)==1 and sum(affected)==6
assert F('7.67')<min(j for j,t in zip(J,affected) if t)<F('7.69')
jbox=[(max(-8,j-32*r0-8*r*t),min(8,j+32*r0+8*r*t)) for j,t in zip(J,affected)]
def run(vals):
 with tempfile.TemporaryDirectory() as td:
  p=Path(td)/'j.json';p.write_text(json.dumps(dict(couplings=vals,reference=[1]*216)))
  z=subprocess.check_output([sys.executable,'-B','-W','error',str(arg.solver),str(arg.bulk),'--couplings-json',str(p)],text=True)
  return json.loads(z)
ref=run([str(x) for x in J]);vary=run([[str(l),str(u)] for l,u in jbox])
assert ref['kind']==vary['kind']=='tree'
Rhi=F(ref['R_hi']);assert F(ref['E_ref'])==sum(J) and Rhi<F(100001,100000)
assert F(vary['coupling_l1_radius'])<F(3,4000)
dlog=(6*280*r)/(1-280*r)+(7776*1120*r0)/(1-1120*r0)
wlog=8*6*5184*r0
jlog=48*r+648*32*r0
tot=dlog+wlog+jlog
low=1-tot;high=Rhi/(1-tot)
assert F(973,1000)<low<high<F(1028,1000)
assert -F(19,5)*high>-4 and -F(1,5)*low<-F(19,100)
print(json.dumps(dict(actual_mass_deck=['-353/1620000','0'],archived_mass='-1/5184',raw_noncentral_seam_quaternion=[str(x) for x in qstar],true_beta8_signed_coupling_stats=dict(n=648,negative=1,affected=6,center_reference_R_width=float(Rhi-1),input_interval_l1_radius=float(F(vary['coupling_l1_radius'])),all_box_relative_radius=float(F(vary['R_hi'])-F(vary['R_lo']))),certified_shared_native_density_ratio=[float(low),float(high)],signed_weighted_midpoint_ratio_per_F_squared=['-4','-19/100'],true_chart_normalized_midpoint_per_F_squared=['-19/5','-1/5'],global_odd_normalized_sign='UNKNOWN')))
