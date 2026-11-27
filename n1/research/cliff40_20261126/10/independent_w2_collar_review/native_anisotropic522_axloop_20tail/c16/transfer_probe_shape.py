"""Fresh sparse native clover-response matrices on each actual output size."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations,combinations_with_replacement
from pathlib import Path
from hashlib import sha256
import json
D=Path(__file__).parent
def pin(f,h):
 b=(D/f).read_bytes();assert sha256(b).hexdigest()==h
 return json.loads(b)
C=pin('finite_cutoff_gauge_probes_certificate.json','5f14faec4982db5b56e6f00270164140345aee9268325047c4247b9d14be37e3')
P=pin('probe_preflight_manifest.json','9356786a1e6d9e003f732c6b24e7d7e87b44e504dba96aac1f3ee5f448e75d9e')
planes=list(combinations(range(4),2));channels=list(combinations_with_replacement(range(6),2))
def key(x,n):return tuple(i%n for i in x)
def sh(x,i,sgn,n):return tuple((z+(sgn if i==j else 0))%n for j,z in enumerate(x))
def clover(pattern,n):
 l=defaultdict(int)
 for x,d,k in pattern:
  e=key(x,n),d
  assert e not in l
  l[e]=k
 X=[];Y=[]
 # An oriented link contributes only to the incident positive/oriented plaquettes.
 for u,v in planes:
  a=defaultdict(int)
  for (x,d),k in l.items():
   if d==u:a[x]+=k;a[sh(x,v,-1,n)]-=k
   if d==v:a[sh(x,u,-1,n)]+=k;a[x]-=k
  b,c=defaultdict(int),defaultdict(int)
  for x,k in a.items():
   for y in (x,sh(x,u,1,n),sh(x,v,1,n),sh(sh(x,u,1,n),v,1,n)):
    b[y]+=k;c[y]+=k**3
  X.append(b);Y.append(c)
 dot=lambda x,y:sum(a*y.get(i,0) for i,a in x.items())
 return [[dot(X[i],X[j]) for i,j in channels],
         [dot(X[i],Y[j])+dot(Y[i],X[j]) for i,j in channels]]
def inv(A):
 n=len(A);v=[list(row)+[Q(i==j) for j in range(n)] for i,row in enumerate(A)]
 piv=[]
 for j in range(n):
  i=next((i for i in range(j,n) if v[i][j]),None)
  if i is None:return None
  v[i],v[j]=v[j],v[i];piv.append(v[j][j])
  v[j]=[k/v[j][j] for k in v[j]]
  for k in range(n):
   if k==j:continue
   a=v[k][j];v[k]=[x-a*y for x,y in zip(v[k],v[j])]
 return [r[n:] for r in v]
def rank(A):
 v=[list(map(Q,a)) for a in A];b=0
 for j in range(len(v[0])):
  i=next((i for i in range(b,len(v)) if v[i][j]),None)
  if i is None:continue
  v[i],v[b]=v[b],v[i]
  for i in range(b+1,len(v)):
   a=v[i][j]/v[b][j]
   v[i]=[x-a*y for x,y in zip(v[i],v[b])]
  b+=1
 return b
def sha(x):
 return sha256(json.dumps(x,separators=(',',':'),sort_keys=True).encode()).hexdigest()
def evaluate(f,n):
 M=[clover(r['links'],n)[0 if r['order']==2 else 1] for r in P['rows']]
 row_s=[Q(-1,32)]*20+[Q(1,768)]
 out=[[Q(v)*s for v in r] for r,s in zip(M,row_s)]
 iq=inv(out)
 gs=None
 if iq:
  assert all(sum(iq[i][k]*out[k][j] for k in range(21))==Q(i==j) for i in range(21) for j in range(21))
  es=[i for i,(a,b) in enumerate(C['channels']) if a==b and a[0]==0]
  gs=[-sum(iq[i][j] for i in es)/3 for j in range(21)]
 return dict(fine_period=f,coarse_period=n,landed_support=sorted({key(x,n)+(d,) for r in P['rows'] for x,d,k in r['links']}),fine_coarse_ratio=f//n,
  period_four_compatible=f%4==n%4==0,rank2=rank(M[:20]),rank21=rank(M),integer_rows=M,
  local_I_O_geometry_pin=sha({'fine':f,'coarse':n,'arcs':[[key(x,n)+(d,k,) for x,d,k in r['links']] for r in P['rows']]}),
  gain=None if gs is None else list(map(str,gs)),gain_sign=None if gs is None else [(g>0)-(g<0) for g in gs])
def main():
 x=[evaluate(f,n) for f,n in [(144,48),(48,16),(36,12),(12,4),(27,9)]]
 a,b,c,d,original=x
 assert original['integer_rows']==C['integer_response_matrix']
 assert all(v['integer_rows']==original['integer_rows'] and v['gain']==original['gain'] for v in (a,b,c))
 assert d['integer_rows']!=original['integer_rows'] and d['gain']!=original['gain']
 for v in x:
  v['matrix_matches_period9_after_native_recompute']=v['integer_rows']==original['integer_rows']
  v['gain_matches_period9_after_native_recompute']=v['gain']==original['gain']
 print(json.dumps(dict(outputs=x,source=P['source_commit'],
  physical_scope='probe geometric left inverse only; native signed body/terminal output not transported',
  original_body_same_law='only 48->16 pinned first positive Pf, not subsequent restored history, 36->12 not certified by these inputs'),indent=2))
if __name__=='__main__':main()
