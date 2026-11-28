"""Exact p_E projection of native common-identity terminal noise response."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from collections import defaultdict
from itertools import product
import json
D=Path(__file__).parent
def read(f,pin):
 b=(D/f).read_bytes();assert sha256(b).hexdigest()==pin
 return json.loads(b)
M=read('probe_preflight_manifest.json','9356786a1e6d9e003f732c6b24e7d7e87b44e504dba96aac1f3ee5f448e75d9e')
C=read('finite_cutoff_gauge_probes_certificate.json','5f14faec4982db5b56e6f00270164140345aee9268325047c4247b9d14be37e3')
B=[[Q(u) for u in row] for row in C['inverse_response_matrix']]
E=[i for i,(a,b) in enumerate(C['channels']) if a==b and a[0]==0]
p=[-sum(B[i][j] for i in E)/3 for j in range(21)]
rows=[{tuple(x)+(d,):Q(k) for x,d,k in r['links']} for r in M['rows']]
assert [r['order'] for r in M['rows']]==[2]*20+[4] and p[20]==0
K=defaultdict(Q)
for j,row in enumerate(rows[:20]):
 for e,f in product(row,repeat=2):K[e,f]+=p[j]*row[e]*row[f]
K={k:v for k,v in K.items() if v}
L={e for e,f in K}; assert len(L)==324 and len(E)==3
assert all(K[e,f]==K[f,e] for e,f in K)
def sparse_AB(P):
 # Only legitimate unmarked predictor links may be I, supplied by known control.
 def q(e):return P.get(e,(1,0,0,0))
 A=sum(K[e,e]*q(e)[0] for e in L)
 Bt=sum(v*sum(u*w for u,w in zip(q(e)[1:],q(f)[1:])) for (e,f),v in K.items())
 Br=sum(p[j]*sum(sum(a*q(e)[i] for e,a in rows[j].items())**2 for i in (1,2,3)) for j in range(20))
 assert Bt==Br
 return A,Br
def _box(a):
 x,y=map(Q,a);assert x<=y
 return x,y
def _plus(a,b):return a[0]+b[0],a[1]+b[1]
def _prod(a,b):
 z=[u*v for u,v in product(a,b)];return min(z),max(z)
def gate(k,packet,law_pin):
 if not isinstance(packet,dict) or not law_pin or set(packet)!= {'binding','signed_Z','A','B','S','A_minus_kB3_times_S'} or packet['binding']!=law_pin:
  return 'UNKNOWN_SAME_LAW_MOMENTS'
 k=Q(k);assert 1<=k<=2 # selected intake strip, formula valid beyond
 if _box(packet['signed_Z'])[0]<=0:return 'UNKNOWN_SIGNED_Z'
 I=lambda x:(x,x)
 a,b,s,rs=(_box(packet[j]) for j in ('A','B','S','A_minus_kB3_times_S'))
 r=_plus(a,_prod(I(-k/3),b))
 cov=_plus(rs,_prod(I(-1),_prod(r,s)))
 out=_prod(I(Q(1,8)),_plus(_plus(a,_prod(I(-2*k/3),b)),_prod(I(k),cov)))
 return {'status':'ARITHMETIC_ASSUMES_INDEPENDENTLY_CERTIFIED_MOMENT_BOXES','slope':list(map(str,out))}
def row_rank():
 v=[[sum(rows[j].get(e,0)*k for e,k in rows[i].items()) for j in range(20)] for i in range(20)]
 r=0
 for j in range(20):
  i=next((i for i in range(r,20) if v[i][j]),None)
  if i is None:continue
  v[r],v[i]=v[i],v[r]
  for u in range(r+1,20):
   f=v[u][j]/v[r][j]
   v[u]=[a-f*b for a,b in zip(v[u],v[r])]
  r+=1
 return r
def main():
 assert row_rank()==20
 off=[(e,f,v) for (e,f),v in K.items() if e!=f]
 e,f,u=max(off,key=lambda x:abs(x[2]))
 a=(Q(3,5),0,0,Q(4,5));b=a[:3]+(-a[3],)
 x=sparse_AB({e:a,f:a});y=sparse_AB({e:a,f:b})
 assert x[0]==y[0] and x[1]-y[1]==4*u*Q(16,25)!=0
 tr=sum(K[e,e] for e in L)
 assert sparse_AB({})==(tr,0)
 print(json.dumps(dict(source=M['source_commit'],native_shape_rows=21,nonzero_projected_rows=20,projector_row_rank=20,links=len(L),
  offdiag_ordered_nonzero=len(off),trace_K=str(tr),
  maximal_exact_offdiag=[e,f,str(u)],same_scalar_opposed_vector_difference_exact=str(x[1]-y[1]),
  genuine_geometry=True,actual_full_predictor_moment_admission=gate(1,None,None),
  negative_control_scope='legal coarse SU2 predictor tuples only, not proven as fine/tag images'),indent=2))
if __name__=='__main__':main()
