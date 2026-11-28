from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import factorial,comb
from check import I
import json
p=Path('fifth-positive-spatial9.json')
assert sha256(p.read_bytes()).hexdigest()=='14365df73d08095e47b76d8aac67d1c69ece838a4dab609aa4bc633d9b80f914'
z=json.loads(p.read_text());x=F(z['h0_exact']);b=8*x;A=64*(1-x*x)
assert 0<b<8 and 0<A<8
Z0=I(*z['native_bare_mass_exact']); assert Z0.h<1049
# J0=sinh(k)/k and J2=E[P2(mu) exp(k mu)] from exactly uniform mu.
def a0(j):return F(1,(2*j+1)*factorial(2*j))
def a2(j):return F(2*j,(2*j+1)*(2*j+3)*factorial(2*j))
def H(k):return a2(k+1)
def tail_base(k):return F(8**k,factorial(2*k))/(1-F(8,(2*k+1)*(2*k+2)))
j=25
J0lo=sum(a0(i)*A**i for i in range(j))
J2hi=sum(a2(i)*A**i for i in range(j))+tail_base(j)
ratio=J2hi/J0lo
assert ratio<F(3,10)
Md=F(9,4)*F(78,1000)*F(3,10)
physical_abs=Md*Z0.h*ratio
assert physical_abs<F(16)
# Entire analytic kernel A exp(b t) H(A(1-t²)), t=U0, and Q=UᵀT U.
# P_M(t) before weighted center folding, chosen from actual envelopes.
HN=sum(H(k)*A**k for k in range(12))
e8=F(68,25)**8
def err(n,k):
 E=F(8**(n+1),factorial(n+1))/(1-F(8,n+2))
 # H(s) tail bounded by a2(j+1)<=1/(2j+2)!.
 tH=F(8**k,factorial(2*k+2))/(1-F(8,(2*k+3)*(2*k+4)))
 hp=sum(H(j)*A**j for j in range(k))
 return A*Md*(E*hp+e8*tH)
out=[]
for t in (8,10,12,14):
 c=min((n+2*(k-1),n,k,err(n,k)) for n in range(20,60)for k in range(5,19)if err(n,k)<F(1,10**t))
 L,n,k,e=c
 out.append(dict(target_raw_err='1e-%d'%t,degree=L,exponential_order=n,H_terms=k,
                 original_raw_error_upper_display=float(e)))
# Provide a frozen exact rational coefficient vector for the consumer's moments.
sel=out[2];n=sel['exponential_order'];k=sel['H_terms'];m=sel['degree']
C=[F(0)]*(m+1)
for j in range(n+1):
 for l in range(k):
  for i in range(l+1):
   C[j+2*i]+=A*b**j/factorial(j)*H(l)*A**l*comb(l,i)*(-1)**i
assert len(C)==61
for x0 in [F(-1),F(0),F(1),F(1,3)]:
 assert sum(c*x0**j for j,c in enumerate(C))==A*sum(b**j*x0**j/factorial(j) for j in range(n+1))*sum(H(j)*(A*(1-x0*x0))**j for j in range(k))
print(json.dumps(dict(status='NATIVE_FULL_QSW_SPIN2_REMAINDER_UNIFORM_ENTIRE_KERNEL_CONTRACTION_NOT_SIGN',
 h0_exact=str(x),kappa_max_squared_display=float(A),
 physical_J2_to_J0_max_upper_display=float(ratio),
 native_Z0_upper_display=float(Z0.h),whole_fixed_h_native_unsigned_P2_raw_upper_display=float(physical_abs),
 previous_abs_bound_55_23_tightened=True,single_source_sensitive_invariant='Q=Uvec^T T(q,s,w;x) Uvec',
 global_raw_uniform_wilson_kernel_truncation_certs=out,
 exact_degree60_coefficients_in_order=list(map(str,C)),exact_degree60_raw_error_upper=str(err(n,k)),
 exact_remaining_signed_functional='sum_n c_n E_mu[Q * U0^n]; retains full original positivity and center pairing',
 no_global_native_mark_sign_inferred=True)))
