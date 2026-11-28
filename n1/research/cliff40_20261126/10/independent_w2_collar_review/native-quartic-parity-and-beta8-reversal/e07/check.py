from fractions import Fraction as F
from itertools import product,combinations
from hashlib import sha256
from pathlib import Path
import argparse,json
ap=argparse.ArgumentParser();ap.add_argument('modes',type=Path);ap.add_argument('gauge',type=Path);a=ap.parse_args()
def load(p,h):
 d=p.read_bytes();assert sha256(d).hexdigest()==h;return d
m=json.loads(load(a.modes,'0befbc121e2e8463443b6cde5d5f655ffead1db0b06aa9b2039001d123231020'))
load(a.gauge,'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e')
assert m['native_input_and_output_dimensions']==216
X=list(product(range(6),repeat=3));I=(1,0,0,0);J=(0,1,0,0)
def mv(x,d):return tuple((v+(i==d))%6 for i,v in enumerate(x))
def path(x,i,j):return [(x,i,1),(mv(x,i),j,1),(mv(x,j),i,-1),(x,j,-1)]
def parity(p):return frozenset((x,i) for x,i,s in p)
def mul(q,p):
 a,b,c,d=q;w,x,y,z=p
 return (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)
def plate(field,p):
 w=I
 for x,i,s in p:
  q=field.get((x,i),I)
  if s<0:q=(q[0],-q[1],-q[2],-q[3])
  w=mul(w,q)
 return w[0]
allp=[path(x,i,j) for x in X for i,j in combinations(range(3),2)]
P=[path((k,0,0),1,2) for k in range(6)]
T=[path((0,0,0),0,1),path((0,0,1),0,1),path((0,0,0),0,2),path((0,1,0),0,2)]
b=frozenset()
for t in T:b^=parity(t)
assert b==parity(P[0])^parity(P[1])
ref={((k,0,0),1):J for k in range(6)}
values=[plate(ref,w) for w in allp]
assert set(values)=={0,1}
assert all(plate(ref,t)==1 for t in T)
assert all(plate(ref,p)==0 for p in P)
h=F(1,2048);c=(1-h*h)/(1+h*h);l=2*h/(1+h*h)
qm=(l,c,0,0);qp=(-l,c,0,0)
for q in (qm,qp):
 assert sum(t*t for t in q)==1
 assert sum((t-z)**2 for t,z in zip(q,J))<(2*h)**2
case=[]
for xv in (qp,qm):
 fields=dict(ref);fields[((0,0,0),1)]=qm;fields[((1,0,0),1)]=xv
 new=[plate(fields,w) for w in allp]
 v=[plate(fields,p) for p in P]
 assert v==[l,xv[0],0,0,0,0]
 assert 8*sum(abs(a-b) for a,b in zip(values,new))<128*h
 case.append([str(x) for x in v[:2]])
# tanh(8)>.99 follows e^16>2^16>199.
assert 2**16>199
loss=1/(1-2*128*h)-1
assert loss==F(1,7) and F(99,100)**4-loss>F(4,5)
mmin=F(1,3)*F(1,2)*4*F(4,5)*l*l
assert mmin>F(1,2)*l*l
print(json.dumps(dict(lattice_spatial_plaquettes=len(allp),nonnegative_baseline_plaquette_counts={str(j):values.count(j) for j in (0,1)},connecting_saft_plaquettes=len(T),coupling_sign_witness_scalar_lifts=case,absolute_Log_Center_Wilson_change_upper=str(128*h),native_center_corr_strict_lower='4/5',beta8_M_k0_minus_k_nonzero_graduated_signs=['negative','positive'],absolute_margin_over_l_squared='8/15',actual_full_V_momentum_order='UNKNOWN')))
