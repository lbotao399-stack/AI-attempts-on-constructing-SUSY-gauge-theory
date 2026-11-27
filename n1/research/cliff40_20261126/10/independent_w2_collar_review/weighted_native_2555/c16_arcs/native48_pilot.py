"""Actual 48->16 flat-control predictor; exact global-conjugation orbit normalization."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from hashlib import sha256
import json
import transfer_probe_shape as G
from preflight_lowrank_native import mul,star,shift,one
HERE=Path(__file__).parent
pins={'native_body_face.md':'d865ad79af2fd359d8fe4621b4fe99e89262aafb7c83153647bf13de27acc8f8','ward_period_conditioning.md':'4bd79e9daf0cf210f93b95e10a1e71c21120c58400b60e380354bcc67f31eacf','Patch.lean':'c85cca3ad0fe6c6394a1396f076121f38e254a45b1573126c9560d4c39577e2a'}
for k,v in pins.items(): assert sha256((HERE/k).read_bytes()).hexdigest()==v
F,C=48,16
p=G.evaluate(F,C)
assert p['rank21']==21 and p['period_four_compatible'] and p['local_I_O_geometry_pin']=='d74595d135beba4db95f41e5477390da5bcbfef29450caf5bdcae87e03097ec2'
w=list(map(Q,p['gain'])); assert w[20]==0
R=[{tuple(z)+(d,):Q(k) for z,d,k in a['links']} for a in G.P['rows']]
E={e for r in R for e in r}
assert len(E)==324
g=(Q(3,5),Q(4,5),Q(0),Q(0));h=(Q(5,13),Q(0),Q(12,13),Q(0))
assert mul(g,h)!=mul(h,g)
def control(delta):
 frames={shift((4,3,5,5),0,delta):g,shift((5,4,5,4),0,delta):h}
 assert all(0<=v<C for x in frames for v in x)
 def f(a):
  xx=tuple(x%F for x in a)
  return frames.get(tuple(x//3 for x in xx),one) if all(x%3==0 for x in xx) else one
 def U(a,d):return mul(f(a),star(f(shift(a,d,1))))
 def walk(a,b,order):
  u=one
  for d in order:
   while a[d]!=b[d]:
    sg=1 if b[d]>a[d] else -1; t=shift(a,d,sg)
    u=mul(u,U(a,d) if sg>0 else star(U(t,d)));a=t
  return u
 def the_prediction(x,d):
  a=tuple(3*u for u in x);b=shift(a,d,3)
  return mul(f(a),star(f(b)))
 def explicit(e,o,order):
  x,d=e[:4],e[4];a=tuple(3*u for u in x);b=shift(a,d,3)
  a1=tuple(i+j for i,j in zip(a,o));b1=tuple(i+j for i,j in zip(b,o))
  return mul(mul(walk(a,a1,order),walk(a1,b1,order)),star(walk(b,b1,order)))
 # Only coarse links incident to the two nonidentity frames can be nontrivial.
 incident={x+(d,) for x in frames for d in range(4)}|{tuple(z%C for z in shift(x,d,-1))+(d,) for x in frames for d in range(4)}
 q={e:the_prediction(e[:4],e[4]) for e in incident}
 for e in (E&incident)|{(15,15,15,15,0)}:
  for o,k in product(((0,0,0,0),(-4,4,-3,2),(4,4,4,4)),((0,1,2,3),(3,2,1,0))):
   assert explicit(e,o,k)==q.get(e,one)
 # Countercheck whole S using exact compact support and all edges in actual period16.
 S=4*C**4+sum(v[0]-1 for v in q.values())
 assert S==sum(the_prediction(x,d)[0] for x,d in product(product(range(C),repeat=4),range(4)))
 A=[];B=[]
 for r in R:
  A.append(sum(k*k*q.get(e,one)[0] for e,k in r.items()))
  B.append(sum(sum(a*q.get(e,one)[j] for e,a in r.items())**2 for j in (1,2,3)))
 z=sum(a*b for a,b in zip(w,A)); y=sum(a*b for a,b in zip(w,B))
 def slope(k):return k*z/8-k*k*y/12
 # log-beta_noise derivative at fixed β_W and m in conjugation orbit; k>0.
 arg=[Q(1),Q(2)]
 if y and 1<Q(3)*z/(4*y)<2:arg.append(Q(3)*z/(4*y))
 s=[slope(k) for k in arg]
 return dict(position_shift=delta,active_nonidentity=len(E&incident),total_nonidentity=len(incident),
   A_by_21=list(map(str,A)),B_by_21=list(map(str,B)),S_all_links=str(S),projected_A=str(z),projected_B=str(y),
   log_beta_noise_slope_k_1_2=list(map(str,(min(s),max(s)))),
   log_beta_noise_slope_at_k1=str(slope(1)),orbit_only=True)
def main():
 a,b=control(0),control(2)
 assert a['S_all_links']==b['S_all_links'] and a['projected_A']!=b['projected_A'] and a['projected_B']!=b['projected_B']
 print(json.dumps(dict(source='literal 48->16, native original periods plus original gauge-flat path branches',
  geometry=p['local_I_O_geometry_pin'],original_quaternions=[list(map(str,u)) for u in (g,h)],
  source_mode='all 21 probes, theta fourth ignored only by exact p_E zero',
  fixtures=[a,b],full_physical_X=None,normalized_body_calibration=False),indent=2))
if __name__=='__main__':main()
