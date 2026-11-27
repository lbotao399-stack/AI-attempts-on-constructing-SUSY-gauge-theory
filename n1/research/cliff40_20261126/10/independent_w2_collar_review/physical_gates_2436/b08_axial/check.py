from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
d0=Path(__file__).parent
pins={'center_axial_law.md':'997692d343366f78148b3b023641011e7fa93a119f78b13f373ad81567835c82',
      'check_mixed.py':'93aea5de934367004ec77acf59fff00685adf2665db89c2231b974624c26ada3',
      'receipt.json':'b79ddf2ae3c8856022dc57ca0b196e7d8cf0a658b23ad68c02694b8f72604fa2'}
for name,hash_ in pins.items():assert sha256((d0/name).read_bytes()).hexdigest()==hash_
exec(compile((d0/'check_mixed.py').read_text().split('out=[]\n',1)[0],'pinned_native_helpers','exec'))
rec=json.loads((d0/'receipt.json').read_bytes())
K=sc(add(T,tr(T),-1),F(1,2))
W=add(eye(n),sc(add(T,tr(T)),F(-1,2)))
for tt in (11,13):
 # Actual bare one-point axial pseudoscalar trace is identically zero on
 # this native neutral source: no spin monomial can contribute trace.
 for a in (3,6):
  for c in (3,6):
   for h in (0,1):
    assert gp([15,a,h,c])[0]!=0
rows=[]
for row in rec['endpoints']:
 m=F(row['m']);Dp=add(sc(eye(n),1+m),tr(T),-1); Dn=tr(Dp)
 assert Dp==add(add(K,W),sc(eye(n),m))
 Gp,Gn=inv(Dp),inv(Dn)
 components={}
 for tt in (11,13):
  alpha=[[F(i==j==tt) for j in range(n)] for i in range(n)]
  flux=add(mul(K,alpha),mul(alpha,K),-1)
  wil=add(mul(W,alpha),mul(alpha,W))
  mass=sc(alpha,2*m)
  src=[flux,wil,mass]
  p=add(add(flux,wil),mass);minus=add(add(sc(flux,-1),wil),mass)
  assert p==add(mul(Dp,alpha),mul(alpha,Dn))
  assert minus==add(mul(Dn,alpha),mul(alpha,Dp))
  Wp=mul(mul(Gn,minus),Gp);Wm=mul(mul(Gp,p),Gn)
  assert Wp==add(mul(alpha,Gp),mul(Gn,alpha))
  assert Wm==add(mul(alpha,Gn),mul(Gp,alpha))
  assert Wp[tt][0]==Gp[tt][0] and Wm[tt][0]==Gn[tt][0]
  hs=[]
  for i,M in enumerate(src):
   # Each term carries its *true* chirality branch. Fock/UV rules not used.
   sx=-1 if i==0 else 1
   l=mul(mul(Gn,sc(M,sx)),Gp)[tt][0]
   r=mul(mul(Gp,M),Gn)[tt][0]
   hs.append((l+r)/2)
  assert sum(hs)==(Gp[tt][0]+Gn[tt][0])/2
  components[tt]=hs
 def deriv(full):
  ff=F(4) if full else F(0)
  cou=[4*(clov3(tt,0,1)*F(4,5)+ff) for tt in (11,13)]
  return [(cou[1]*f-cou[0]*b)/2 for b,f in zip(components[11],components[13])]
 full,elec=deriv(True),deriv(False)
 c1,c2,tau1,tau2,s1,s2=map(F,row['physical_marks_exact'])
 assert sum(elec)==tau2 and sum(full)==s2+2*tau2
 rows.append(dict(m=str(m),full_projected_axial_derivative_parts=list(map(float,full)),
                   electric_projected_axial_derivative_parts=list(map(float,elec)),
                   exact_compiled_full_derivative=str(s2+2*tau2),exact_compiled_tau2=str(tau2)))
# Exact rational active-gap factors for verified endpoint commutator candidate.
for r in (F(1,2),F(99,100),F(999999,1000000)):
 assert (1-r*r)*(1+r**12)/(1-r**12)<=2
print(json.dumps(dict(scope='actual N36 fixed-field neutral clover source, native axial identity and contacts; no interacting transfer overlap claims',
 pins=pins,parts_order=['kinetic_boundary','wilson_breaking','bare_mass'],
 rows=rows,commutator_slope_cap=2,positive_physical_transfer_source_residual_supplied=False),indent=2))
