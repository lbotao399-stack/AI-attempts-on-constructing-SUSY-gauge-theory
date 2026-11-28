import hashlib,json,sys
from fractions import Fraction as F
from pathlib import Path
from check import pts,E,I,B,physical_weights
expected_hash={
 'native.py':'c129963c5b9c737ee5c83c7c5b28647f9a0438cc83bd84d65c5e4337e36f09cd',
}
expected_meta='original_N6_beta8_AP_odd_screw_mminus1_over_5184_central_defects'
def interval(item):
 lo,hi=map(F,item['post_r_interval'])
 assert lo<=hi and hi-lo<F(1,10**35)
 return I(lo,hi)
def join(a,b):
 rows={}
 for shard,f in enumerate((a,b)):
  for idx,line in enumerate(f.read_text().splitlines()):
   row=json.loads(line); n=row['index']
   assert n==idx*2+shard and 0<=n<70 and n not in rows
   assert tuple(map(F,row['point']))==pts[n]
   assert F(row['max_mode_residual_coefficient_outer'])<F(1,10**34)
   rows[n]=row
 assert set(rows)==set(range(70)),('missing checked nodes',sorted(set(range(70))-set(rows)))
 return [rows[i] for i in range(70)]
def muladd(a,x):return sum((v*w for v,w in zip(a,x)),I(0))
def run(rows):
 boxes=[interval(x) for x in rows]
 node_at={q:i for i,q in enumerate(pts)}
 orbit_count=0
 for i,(x,y,u) in enumerate(pts):
  for q,sgn in [((-x,y,-u),-1),((x,-y,-u),1),((-x,-y,u),-1)]:
   if q not in node_at: continue
   r=boxes[node_at[q]]; c=boxes[i]*I(sgn)
   assert max(r.l,c.l)<=min(r.h,c.h),('center orbit disagreement',i,node_at[q],sgn)
   orbit_count+=1
 co=[muladd([I(c) for c in row],boxes) for row in B]
 allowed=[(a+k)%2==1 and (b+k)%2==0 for a,b,k in E]
 assert sum(allowed)==22
 piv={}; reduced_indices=[]
 for z,(x,y,u) in enumerate(pts):
  row=[x**a*y**b*u**k for keep,(a,b,k) in zip(allowed,E) if keep]
  for j,v in piv.items():
   if row[j]:
    c=row[j];row=[p-c*q for p,q in zip(row,v)]
  j=next((j for j,h in enumerate(row) if h),None)
  if j is not None:piv[j]=[h/row[j] for h in row];reduced_indices.append(z)
 assert len(piv)==22
 assert all(c.l<=0<=c.h for keep,c in zip(allowed,co) if not keep)
 L=sum(3**k*max(abs(c.l),abs(c.h)) for keep,(_,_,k),c in zip(allowed,E,co) if keep)
 # Early computation with exact nodal vectors avoids coefficient cancellation.
 raw=muladd(physical_weights(),boxes)
 tail=F(3,100)*L
 assert raw.l>tail
 # The original free physical D0 gap is >1/2 by its exact torus modes;
 # det M has modulus <=5^36. Use 3000>exp(8) by the Taylor series.
 from math import factorial
 assert sum(F(8**n,factorial(n)) for n in range(40))+F(8**40,factorial(40))/(1-F(8,41))<3000
 Dcap=3000*5**18
 return dict(status='STRICT_LOCAL_FIXED_EXTERIOR_NOT_THERMAL_SIGN',profile=expected_meta,
  nodes=len(boxes),center_orbit_checks=orbit_count,forced_zero_coefficients=48,reduced_exact_unisolvent_indices=reduced_indices,max_node_width_display=float(max(x.h-x.l for x in boxes)),
  L_upper=str(L), L_upper_display=float(L),
  numerator_N12=[str(raw.l),str(raw.h)], numerator_N12_display=[float(raw.l),float(raw.h)],
  numerator_all_harmonics=[str(raw.l-tail),str(raw.h+tail)],
  numerator_all_harmonics_display=[float(raw.l-tail),float(raw.h+tail)],
  positive_conditional_expectation_lower=str((raw.l-tail)/Dcap),
  positive_conditional_expectation_lower_display=float((raw.l-tail)/Dcap))
def sh(f):return hashlib.sha256(f.read_bytes()).hexdigest()
if __name__=='__main__':
 root=Path(__file__).resolve().parent
 assert sh(root.parent/'e07_screw_lowN_true_shared_face'/'native.py')==expected_hash['native.py']
 assert sh(root.parent/'e07_screw_lowN_true_shared_face'/'check.py')=='fdea56ef242bc57c276b5a9302e4aa13eac2ebf9793bc88e8936f08af27c3c83'
 from argparse import ArgumentParser
 arg=ArgumentParser()
 arg.add_argument('shard',nargs=2,type=Path); arg.add_argument('--out',type=Path,required=True)
 a=arg.parse_args(); rows=join(*a.shard)
 cert={'format':'native-marked-node-interval-v1','reference_source_sha256':expected_hash['native.py'],
       'points':[r['point'] for r in rows],'intervals':[r['post_r_interval'] for r in rows],
       'source_digests': {p.name:sh(p) for p in a.shard}}
 res=run(rows); a.out.write_text(json.dumps({'certificate':cert,'result':res},indent=2)+'\n')
 print(json.dumps(res))
