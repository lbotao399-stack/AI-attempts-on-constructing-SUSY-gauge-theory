"""Deterministic original StepData predictor on one explicitly gauge-flat nonidentity field."""
import project_native_noise as P
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from itertools import product
import json
D=Path(__file__).parent
for n,h in {'Patch.lean':'c85cca3ad0fe6c6394a1396f076121f38e254a45b1573126c9560d4c39577e2a',
'Block.lean':'f6c75b9e072cf30c89a7a5974d62584d37e429cc575f0c2203dea0a6a7a3c341'}.items():
 assert sha256((D/n).read_bytes()).hexdigest()==h
one=(Q(1),Q(0),Q(0),Q(0))
# Make nonidentity physical link coordinates using two noncommuting periodic site frames.
frames={(4,3,5,5):(Q(3,5),Q(4,5),Q(0),Q(0)),(5,4,5,4):(Q(5,13),Q(0),Q(12,13),Q(0))}
def mul(a,b):
 w,x,y,z=a;v,p,q,r=b
 return(w*v-x*p-y*q-z*r, w*p+x*v+y*r-z*q, w*q-x*r+y*v+z*p, w*r+x*q-y*p+z*v)
def star(a):return(a[0],-a[1],-a[2],-a[3])
def shift(x,mu,i):
 y=list(x);y[mu]+=i;return tuple(y)
def F(x):
 xx=tuple(i%27 for i in x)
 return frames.get(tuple(i//3 for i in xx),one) if all(i%3==0 for i in xx) else one
def U(x,mu):return mul(F(x),star(F(shift(x,mu,1))))
def travel(a,b,order):
 M=one
 for mu in order:
  while a[mu]!=b[mu]:
   s=1 if b[mu]>a[mu] else -1
   c=shift(a,mu,s); M=mul(M,U(a,mu) if s>0 else star(U(c,mu)));a=c
 assert a==b
 return M
def transform(e):
 x,mu=e[:4],e[4]; a=tuple(3*y for y in x);b=shift(a,mu,3)
 # Analytic native flat branch: all based transports telescope; all positively
 # weighted predictor offsets yield this same exact connector.
 return mul(F(a),star(F(b)))
def explicit_connector(e,o,order):
 x,mu=e[:4],e[4]; a=tuple(3*y for y in x);b=shift(a,mu,3)
 aa=tuple(x+y for x,y in zip(a,o));bb=tuple(x+y for x,y in zip(b,o))
 return mul(mul(travel(a,aa,order),travel(aa,bb,order)),star(travel(b,bb,order)))
def preflight(qp):
 # B only 20 low-rank row norms; polygon-normalization radii exact dyadic.
 den=1<<20
 def center(x):
  mid=Q((x*den).__floor__(),den)
  return mid,x-mid
 approx={e:tuple(center(x) for x in qp[e]) for e in P.L}
 A=B=ea=eb=Q()
 for e,L in approx.items():
  w,r=L[0]; a=P.K[e,e]
  A+=a*w;ea+=abs(a)*r
 for j,row in enumerate(P.rows[:20]):
  coeff=P.p[j]
  for i in (1,2,3):
   s=sum(k*approx[e][i][0] for e,k in row.items())
   r=sum(abs(k)*approx[e][i][1] for e,k in row.items())
   B+=coeff*s*s;eb+=abs(coeff)*(2*abs(s)*r+r*r)
 return A,B,ea,eb
def main():
 assert all(sum(x*x for x in g)==1 for g in frames.values())
 assert mul(*frames.values())!=mul(*reversed(frames.values()))
 p={e:transform(e) for e in P.L}
 touched=[e for e,u in p.items() if u!=one]
 assert touched
 for e in touched+[next(e for e,v in p.items() if v==one)]:
  for o,order in product(((0,0,0,0),(-4,4,-3,2),(4,4,4,4)),((0,1,2,3),(3,2,1,0))):
   assert explicit_connector(e,o,order)==p[e]
 A,B=P.sparse_AB(p)
 S=sum(transform(tuple(x)+(mu,))[0] for x,mu in product(product(range(9),repeat=4),range(4)))
 AA,BB,ea,eb=preflight(p)
 assert B and ea and eb and abs(AA-A)<=ea and abs(BB-B)<=eb
 occ=sum(len(row) for row in P.rows[:20])
 out=dict(coarse_native_period=9,fine_native_period=27,L=3,J=4,
  branch='usesMin and usesBest exactly; center + lexical axis order tag, all positive tags same Q',
  whole_field_construction='U(x,i)=F(x)F(x+ei)^-1 on original compact torus',
  nonidentity_probe_links=len(touched),actual_exact_A=str(A),actual_exact_B=str(B),actual_whole_S=str(S),
  B_cert_error_2pow_minus20_quantization=str(eb),A_cert_error_2pow_minus20_quantization=str(ea),
  row_nonzeros=occ,lowrank_vector_components=60,lowrank_component_multiply_adds=3*occ,
  dense_nonzero_ordered_entries=len(P.K),scope='genuine legal pure-gauge U/tag provider fixture; not an integrated input law, no C16 slope')
 print(json.dumps(out,indent=2))
if __name__=='__main__':main()
