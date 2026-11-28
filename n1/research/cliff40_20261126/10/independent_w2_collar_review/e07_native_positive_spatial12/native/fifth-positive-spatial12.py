from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from scipy.optimize import linprog
import numpy as np,json
P=Path('fifth-positive-spatial9.py')
assert sha256(P.read_bytes()).hexdigest()=='44ec283d979c4917d1cb79ed25ff610d7bc7dd1dac755a835955816fb7130248'
r=P.read_text(); r=r[:r.index('deck=list(product')]; exec(compile(r,str(P),'exec'),globals())
base_fun=fun
@lru_cache(None)
def integ_r(p,j):
 return sum((I((-1)**k*comb(j,k))*tm(40,p+2*k) for k in range(j+1)),I(0)).div(tm(40,0))
@lru_cache(None)
def scalar_sphere(d,l):
 return sum(F((-1)**j*comb(l,j),2*(d+j)+1) for j in range(l+1))
@lru_cache(None)
def diag(n,k,ax):
 out=I(0)
 for l in range(min(k,n-k)+1):
  a=n-k-l;b=k-l
  g=(-1)**l *comb(k,l)*comb(n-k,l)
  for d in range((a+b)//2+1):
   p=2*d
   z=sum((-1)**i*comb(b,i)*comb(a,p-i) for i in range(max(0,p-a),min(b,p)+1))
   if z:
    c=g*(-1)**d*z*scalar_sphere(d+ax//2,l)
    out=out+I(c)*integ_r(a+b-p,d+ax//2+l)
 return out
@lru_cache(None)
def cosx(n):
 if n<0:return cosx(-n)
 if n<2:return (F(1),x)[n]
 return 2*x*cosx(n-1)-cosx(n-2)
def mixed(a,b,L=25):
 outer_sum=I(0)
 for n in range(L+1):
  # q is central; s/w transforms diagonal in the actual h-axis.
  inner=sum((I(cosx(n-2*k))*diag(n,k,a)*diag(n,k,b) for k in range(n+1)),I(0))
  outer_sum=outer_sum+I(F(1,4))*I(*Ib(n+1,8))*one(24,n,q0)*inner
  # Independent weighted character check at a few orders.
  if n<=7:
   for c in [0,2,4]:
    z=sum((diag(n,k,c) for k in range(n+1)),I(0));v=one(40,n,unity,c)
    assert max(z.l,v.l)<=min(z.h,v.h)
 k=L+2;tail=F(k*k*4**k,4*factorial(k))/(1-F(16,k+1))/(1-F(4*(k+1),k*k))
 return outer_sum+I(-tail,tail)
w4=outer(q0,unity,(0,0,0,0,1),2,0)
s4=outer(q0,unity,unity,1,4)
sw22=mixed(2,2);check20=mixed(2,0)
assert max(check20.l,Phi[4].l)<=min(check20.h,Phi[4].h) and sw22.l>0
mom=[Z0]+Phi+[w4,s4,sw22]
def fun(q,s,w):
 x,a=q[:2];_,b=s[:2];z,c=w[:2];f=x*(1-x*x)
 return base_fun(q,s,w)+[f*z**4,f*b**4,f*b*b*c*c]
deck=list(product(qset,sset,wset));Y=[fun(*p) for p in deck]
Yn=np.array(Y,dtype=float).T
target=np.array([float(((z.l+z.h)/2)/((Z0.l+Z0.h)/2)) for z in mom])
gen=np.random.Generator(np.random.PCG64(21781));obj=gen.uniform(-1,1,len(deck))
R=linprog(obj,A_eq=Yn,b_eq=target,bounds=(0,None), method='highs')
assert R.success
J=list(map(int,np.where(R.x>1e-11)[0]));assert len(J)==len(mom)==12
B=[list(v) for v in zip(*(Y[j] for j in J))];Bi=inverse(B)
weights=[sum((I(f)*m for f,m in zip(row,mom)),I(0)) for row in Bi]
assert min(w.l for w in weights)>0
for row,p in zip(B,mom):
 L=sum((I(a)*v for a,v in zip(row,weights)),I(0))
 assert L.l<=p.l<=p.h<=L.h
a=F(49,625);b=F(9,25);Rmom=moment(32,1,0)+I(-1)*moment(32,3,0)
analytic_null=I((1-x*x))*Rmom*(w4+I(-(a+b))*Phi[5]+I(a*b)*Phi[0])
manual=sum((ww*I((1-x*x)*q[0]*(1-q[0]**2)*(w[0]**2-a)*(w[0]**2-b))*Rmom
       for ww,i in zip(weights,J) for q,s,w in [deck[i]]),I(0))
true=I(*N['full_native_wilson_marked_polynomial_null_mode_integral_raw_exact'])
assert max(analytic_null.l,manual.l,true.l)<=min(analytic_null.h,manual.h,true.h)
assert manual.h-manual.l<F(1,10**7)
# Genuinely missing angular pair: s_parallel² w_parallel^4.
miss=mixed(2,4)
approx=sum((WW*I(q[0]*(1-q[0]**2)*s[1]**2*w[1]**4) for WW,i in zip(weights,J) for q,s,w in [deck[i]]),I(0))
failure=approx+I(-1)*miss
assert failure.l>0 or failure.h<0
def enc(t):return [str(t.l),str(t.h)]
def fl(t):return [float(t.l),float(t.h)]
print(json.dumps(dict(status='POSITIVE_NATIVE_SPATIAL_MOMENTS_INCLUDING_PRIOR_NULL_AND_COUPLED_AXIS',h0_exact=str(x),
 candidate_deck_size=len(deck),support_count=len(J),indices=J,positive_raw_weights_exact=list(map(enc,weights)),
 all_weights_positive=True,min_positive_weight_lower_display=float(min(w.l for w in weights)),
 spatial_node_quaternions_exact=[[[str(v) for v in q]for q in deck[i]]for i in J],
 new_full_wilson_moments_display=list(map(fl,(w4,s4,sw22))),one_leg_control_display=fl(check20),
 correlated_axis_moment_names=['q_odd*w0^4','q_odd*s_axis^4','q_odd*s_axis^2*w_axis^2'],
 prior_omitted_mode_now_algebraically_matched=True,matched_prior_null_display=fl(manual),
 still_missing_pair_true_display=fl(miss),still_missing_pair_numerical_rule_display=fl(approx),
 still_missing_pair_discrepancy_display=fl(failure))))
