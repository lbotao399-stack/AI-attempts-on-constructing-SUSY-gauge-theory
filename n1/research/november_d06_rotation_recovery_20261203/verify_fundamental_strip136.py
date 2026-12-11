"""Exact finite checks of the new fundamental strip component/geometric algebra.
No simulation of Wilson measure, RP, or analytic entropy proved here.
"""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha1
from random import Random
from itertools import product
from math import isqrt

here=Path(__file__).resolve().parent
scope="n1/research/november_d06_rotation_recovery_20261203"
pins={
 "actual_reflected_strip_moments.md":("r94_research","cf11ba11c3c2b4897555913fa5e36de0b4096aee"),
 "source_transfer_theorem.md":("r135_leads/replay_repo/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input","75324f1cb1179284b54652d2eb2dc8f16e2087a5"),
 "critical_mass_all_ap_reflection.md":("r131_leads/historical/n1/research/october_ym_majorana_20261124/wilson/signed_window","be98d82487246de323997d672db2f502a037ea08"),
 "center_quotient_covariant_transport.md":("r135_leads/replay_repo/"+scope,"cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9"),
 "compressed_gibbs_heatbath.md":("r135_leads/replay_repo/"+scope,"69cec95f49d52927e6a12e564e7cd27e2de68d43"),
 "collective134.md":("r135_leads/replay_repo/"+scope,"97ad7d945335f44be0571344c4142ff9559f9e96"),
 "observation134.md":("r135_leads/replay_repo/"+scope,"85075931978ed840c8ded1a6905d6971b9dc17e0"),
 "orbit_middle135.md":("r135_research","b2e3a222845b2395fc0fb33ac53245cdecd5db94"),
 "capped_source_trace135.md":("r135_research","754a39db6bee776b6476764634c341c3329efa33"),
}
def gitblob(p):
 b=p.read_bytes()
 return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,(folder,pin) in pins.items():
 candidates=[here/name,here/'source_pin_all_ap_reflection_be98.md',here.parent/folder/name,here.parent/'r135_leads/replay_repo'/scope/name,
             here.parent/'team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input'/name,
             here.parent/'october_ym_majorana_20261124/wilson/signed_window'/name]
 assert any(p.is_file() and gitblob(p)==pin for p in candidates),name
rng=Random(136)
one=(Q(1),Q(0),Q(0),Q(0)); zero=(Q(0),)*4
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def mul(a,b):
 w,x,y,z=a; v,p,q,r=b
 return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)
def inv(a): return (a[0],-a[1],-a[2],-a[3])
def quat():
 x,y,z=(Q(rng.randrange(-4,5),rng.randrange(1,5)) for j in range(3))
 n=x*x+y*y+z*z; d=1+n
 q=((1-n)/d,2*x/d,2*y/d,2*z/d)
 assert dot(q,q)==1
 return q
nc=ng=nstrip=npol=0
for _ in range(120):
 x,y,z,g,h=(quat() for j in range(5))
 a=sub(x,z); b=sub(y,z); dd=sub(x,y)
 assert dot(dd,dd)==dot(a,a)+dot(b,b)-2*dot(a,b)
 gx,gy,gz=(mul(mul(g,v),inv(h)) for v in [x,y,z])
 assert dot(sub(gx,gz),sub(gy,gz))==dot(a,b)
 assert dot(sub(gx,gy),sub(gx,gy))==dot(dd,dd)
 assert dot(sub(mul(x,inv(y)),one),sub(mul(x,inv(y)),one))==dot(dd,dd)
 assert dot(sub(x,one),sub(x,one))==2*(1-x[0])
 # -I is not identity in fundamental but adjoint conjugation trivial.
 minus=(-Q(1),Q(0),Q(0),Q(0))
 assert mul(mul(minus,x),inv(minus))==x and dot(sub(minus,one),sub(minus,one))==4
 nc+=1
# Literal four-dimensional noncommuting axial-tree path commutation:
# moving one step across a whole later-axis block generates a width-one rectangle.
for size in [2,3,4]:
 edges={}
 def advance(v,k):
  out=list(v);out[k]+=1;return tuple(out)
 def link(v,k):
  if (v,k) not in edges: edges[v,k]=quat()
  return edges[v,k]
 def path(seq,start=(0,0,0,0)):
  v=start;q=one
  for k in seq:
   q=mul(q,link(v,k));v=advance(v,k)
  return q,v
 for _ in range(32):
  k=rng.randrange(4);v=tuple(rng.randrange(size-(j==k)) for j in range(4))
  word=[j for j in range(4) for _ in range(v[j])]
  src=word+[k]; dst=sorted(src)
  qa,va=path(src); qb,vb=path(dst)
  assert va==vb
  hol=mul(qa,inv(qb)); accum=one
  # Each intermediate has prefix, later-coordinate block+new step, same suffix.
  cur=src[:];pos=len(cur)-1
  for j in reversed(range(k+1,4)):
   n=v[j]
   if not n: continue
   assert cur[pos-n:pos]==[j]*n and cur[pos]==k
   pref=cur[:pos-n];suf=cur[pos+1:]
   new=pref+[k]+[j]*n+suf
   pre,root=path(pref)
   a,aa=path([j]*n+[k],root);b,bb=path([k]+[j]*n,root);assert aa==bb
   rectangle=mul(a,inv(b))
   actual,_=path(cur);newq,_=path(new)
   delta=mul(actual,inv(newq))
   assert delta==mul(mul(pre,rectangle),inv(pre))
   assert dot(sub(delta,one),sub(delta,one))==dot(sub(rectangle,one),sub(rectangle,one))
   accum=mul(accum,delta);cur=new;pos-=n;nstrip+=1
  assert cur==dst and accum==hol
  ng+=1
# Finite noncommuting projector/colored A squares, trace P A A*
# is nonnegative despite generally nonzero commutator.
for _ in range(120):
 d=5;A=[[Q(rng.randrange(-6,7),9) for j in range(d)] for i in range(d)]
 keep=[rng.randrange(2) for i in range(d)]
 sq=sum(keep[i]*sum(A[i][j]**2 for j in range(d)) for i in range(d))
 AS=[[sum(A[i][k]*A[j][k] for k in range(d)) for j in range(d)] for i in range(d)]
 assert sq==sum(keep[i]*AS[i][i] for i in range(d))>=0
 assert (sum(keep[i]*AS[i][i] for i in range(d)))==sum(keep[i]*AS[j][j] for i in range(d) for j in range(d) if i==j)
 npol+=1
# Exact dyadic recurrence with arbitrary nonnegative residual and negative values.
nd=nb=0
for _ in range(160):
 D=Q(rng.randrange(0,25),13);base=D;e=Q(rng.randrange(0,5),17)
 for j in range(1,10):
  D=2*D+e-Q(rng.randrange(0,4),23)
  assert D<=2**j*(base+e)-e
  nd+=1
for a in [Q(1,73),Q(5,11),Q(3),Q(22,7)]:
 for x in [Q(i,11) for i in range(11,121)]:
  B=a*x*x;L=Q((x.numerator+x.denominator-1)//x.denominator)
  assert x<=L<=2*x and a*L+B/L<=3*a*x
  nb+=1
print(f'{len(pins)} immutable source pins; {nc} actual real-quaternion invariant polarization and center checks; {ng} noncommuting axial gauge paths, {nstrip} transported width-one strip identities; {npol} projected real square checks; {nd} dyadic error controls; {nb} exact rounding balance checks')
