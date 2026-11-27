from pathlib import Path
from fractions import Fraction as F
import hashlib,json
package=Path(__file__).parent
pins={'check_mixed.py':'93aea5de934367004ec77acf59fff00685adf2665db89c2231b974624c26ada3',
 'receipt.json':'b79ddf2ae3c8856022dc57ca0b196e7d8cf0a658b23ad68c02694b8f72604fa2'}
for f,h in pins.items(): assert hashlib.sha256((package/f).read_bytes()).hexdigest()==h
exec(compile((package/'check_mixed.py').read_text().split('out=[]\n',1)[0],'pinned-mixed-helpers','exec'))
record=json.loads((package/'receipt.json').read_text())
original_link=link
curv0={(s,a,b):clov3(s,a,b) for s in range(n) for a in range(4) for b in range(a+1,4)}
def link(x,mu):
 # Pull back an oriented bond by total inversion R:x->-x, determinant +1.
 y=[-xx for xx in x]
 y[mu]-=1
 return qi(original_link(y,mu))
assert [clov3(t,0,1) for t in (0,11,12,13)]==[F(4,5),0,0,0]
for s in range(n):
 for i in range(4):
  for j in range(i+1,4):
   assert clov3(s,i,j)==curv0[(-s)%n,i,j]
assert n**4+n**3*sum(1-path_f[0] for path_f in [
globals()['path'](t,[(0,1),(1,1),(0,-1),(1,-1)]) for t in range(n)])==act

def PD(z):
 c1,c2,t1,t2,s1,s2=z
 return s2*t1-s1*t2,c1*t2-c2*t1
lo=F(49,100); E2=F(16,25); M2=4
d0=4*E2*(2*M2-E2)*lo**2
rho=F(1,10**8)
assert d0-rho>F(9,2) and F(5,20_000_000)-rho>=F(24,10**8)
rows=[]
for rr in record['endpoints']:
 m=F(rr['m']); Dp=add(sc(eye(n),1+m),tr(T),-1);W=inv(Dp)
 G=inv(add(Dp,J))
 H=add(sc(eye(k),3),mul(mul(B,G),tr(B)),-1)
 E=mul(mul(mul(G,tr(B)),inv(H)),mul(B,G))
 orig=[F(i) for i in rr['physical_marks_exact']]; refl=all_marks(W)
 assert refl==list(map(sum,zip(all_marks(G),all_marks(E))))
 assert refl[2:4]==[0,0] and PD(refl)==(0,0)
 # AP folded convention: (−,+) for I and gamma0. Temporally shifted probe derivative
 # on the pullback has its orientation already incorporated by the complete T0/S0 composition.
 assert W==add(G,E)
 variant=[(a+b)/2 for a,b in zip(orig,refl)]
 bp,dd=PD(variant)
 assert bp==PD(orig)[0]/2
 assert dd<F(-9,2) and ((bp>0) if m<0 else ((bp<0) if m>0 else bp==0))
 rows.append(dict(m=str(m), ref_raw_mark_fractions=[str(x) for x in refl],
   ref_raw_marks_approx=[float(x) for x in refl], reflected_PD=['0','0'],
   equal_weight_pair_mean_fraction=[str(x) for x in variant], paired_B_exact=str(bp),paired_D_exact=str(dd),paired_B=float(bp),paired_D=float(dd)))
print(json.dumps(dict(scope='same exact two distinct gauge fields of equal weight under proper spacetime inversion; no numerical Haar averaging or global claim', strict_local_pair_D_margin='-9/2',strict_local_pair_endpoint_P_margin='24/100000000',pins=pins, rows=rows),indent=2))
