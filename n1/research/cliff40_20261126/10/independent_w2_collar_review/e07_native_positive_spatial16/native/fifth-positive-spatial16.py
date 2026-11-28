from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from functools import lru_cache
from math import comb,factorial
import json
p=Path('fifth-positive-spatial12.py')
assert sha256(p.read_bytes()).hexdigest()=='c407f69e87d370a0fd2804060fc6586e3ace60c42a4a43de4697316687f99f66'
txt=p.read_text()
exec(compile(txt[:txt.index('mom=[Z0]')],str(p),'exec'),globals())
# All e_axis-even s,w powers through four, not just the previously missed (2,4).
block={
(0,0):Phi[0],(2,0):Phi[4],(0,2):Phi[6],(4,0):s4,
(0,4):outer(q0,unity,unity,2,4),(2,2):sw22,
(2,4):mixed(2,4),(4,2):mixed(4,2),(4,4):mixed(4,4)
}
assert max(block[2,4].l,block[4,2].l)<=min(block[2,4].h,block[4,2].h)
pairs=[(0,4),(2,4),(4,2),(4,4)]
mom=[Z0]+Phi+[w4,s4,sw22]+[block[i] for i in pairs]
def fun(q,s,w):
 x,a=q[:2];_,b=s[:2];z,c=w[:2];f=x*(1-x*x)
 return base_fun(q,s,w)+[f*z**4,f*b**4,f*b*b*c*c]+[f*b**i*c**j for i,j in pairs]
deck=list(product(qset,sset,wset));Y=[fun(*p) for p in deck]
# Neutral search originally selected the support; cold proof now uses exact values only.
J=[3600, 3686, 7840, 8452, 9384, 12326, 12385, 13065, 13290, 14588, 16693, 17738, 18205, 18268, 18373, 20528]
assert len(J)==len(set(J))==len(mom)==16
B=[list(v) for v in zip(*(Y[j] for j in J))];Bi=inverse(B)
weights=[sum((I(f)*m for f,m in zip(row,mom)),I(0)) for row in Bi]
assert min(w.l for w in weights)>0
for row,p in zip(B,mom):
 L=sum((I(a)*v for a,v in zip(row,weights)),I(0))
 assert L.l<=p.l<=p.h<=L.h
total=sum(weights,I(0));assert total.l<=Z0.l<=Z0.h<=total.h
# Intentionally outside the block: q_axis² inside the signed odd q weight.
@lru_cache(None)
def rquad(p,j):
 def u(p):
  return sum((I((-1)**k*comb(j,k))*tm(24,p+2*k) for k in range(j+1)),I(0)).div(tm(24,0))
 return u(p+1)+I(-1)*u(p+3)
@lru_cache(None)
def qdiag(n,k,ax):
 out=I(0)
 for l in range(min(k,n-k)+1):
  a=n-k-l;b=k-l
  g=(-1)**l*comb(k,l)*comb(n-k,l)
  for d in range((a+b)//2+1):
   p=2*d
   z=sum((-1)**i*comb(b,i)*comb(a,p-i) for i in range(max(0,p-a),min(b,p)+1))
   if z:
    c=g*(-1)**d*z*scalar_sphere(d+ax//2,l)
    out=out+I(c)*rquad(a+b-p,d+ax//2+l)
 return out
@lru_cache(None)
def w_radial_diagonal(n,k):
 # Full w0² radial insertion, scalar under conjugation.
 return one(40,n,norm2)*I(F(1,n+1))
def triple(qa,sa,wa,L=25,wrad=False):
 out=I(0)
 for n in range(L+1):
  if n<=8:
   assert all(max(u.l,v.l)<=min(u.h,v.h) for u,v in
            [(qdiag(n,k,0),one(24,n,q0)*I(F(1,n+1))) for k in range(n+1)])
  inner=sum((I(cosx(n-2*k))*qdiag(n,k,qa)*diag(n,k,sa)*(w_radial_diagonal(n,k) if wrad else diag(n,k,wa)) for k in range(n+1)),I(0))
  out=out+I(F(n+1,4))*I(*Ib(n+1,8))*inner
 k=L+2;tail=F(k*k*4**k,4*factorial(k))/(1-F(16,k+1))/(1-F(4*(k+1),k*k))
 return out+I(-tail,tail)
V=triple(0,2,2);assert max(V.l,sw22.l)<=min(V.h,sw22.h)
V=triple(2,2,0,wrad=True)
omit=sum((WW*I(q[0]*(1-q[0]**2)*q[1]**2*s[1]**2*w[0]**2) for WW,i in zip(weights,J) for q,s,w in [deck[i]]),I(0))
bad=omit+I(-1)*V;assert bad.l>0 or bad.h<0
def enc(p):return [str(p.l),str(p.h)]
def fl(p):return [float(p.l),float(p.h)]
print(json.dumps(dict(status='POSITIVE_FULL_S_W_EVEN_AXIAL_POWER4_BLOCK_AND_EXACT_TRIPLE_MODE_HOLDOUT',
 h0_exact=str(x),candidate_deck_size=len(deck),support_count=len(J),indices=J,
 all_exact_weights_positive=True,positivity_margin_lower_display=float(min(w.l for w in weights)),
 positive_raw_weights_exact=list(map(enc,weights)),moments_exact=list(map(enc,mom)),
 spatial_node_quaternions_exact=[[[str(v) for v in q] for q in deck[i]] for i in J],
 exact_native_bare_mass_display=fl(Z0),L1_equal_exact_native_bare_mass=True,
 entire_even_axial_power4_block_moment_display={str(k):fl(v) for k,v in block.items()},
 formerly_missing_pair_now_exact=True,quantitative_three_leg_holdout_true_display=fl(V),
 quantitative_three_leg_holdout_cubature_display=fl(omit),quantitative_three_leg_holdout_discrepancy_display=fl(bad),
 no_native_full_source_or_new_samples_inferred=True)))
