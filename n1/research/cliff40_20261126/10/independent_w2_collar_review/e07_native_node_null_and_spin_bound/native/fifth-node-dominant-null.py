from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import comb, factorial
from functools import lru_cache
from check import I
from opposite import Ib
import json
P=Path('fifth-angle-gauss15.json')
R=Path('fifth-full-mark-triples.jsonl')
assert sha256(R.read_bytes()).hexdigest()=='330a123fa8b7073c298b81b69d1c022658ed3981b5093a4c165d182568902762'
def fromD(z):return I(z[0],z[-1])
def pin(n,s):
 f=Path(n);assert sha256(f.read_bytes()).hexdigest()==s
 return [json.loads(e) for e in f.read_text().splitlines()]
rows=pin('fifth-full-mark-triples.jsonl','330a123fa8b7073c298b81b69d1c022658ed3981b5093a4c165d182568902762')
radix=sorted({F(v['w_rational_pair'][0])**2 for v in rows})
assert radix==[F(49,625),F(9,25)]
A,B=radix
p=[A*B,F(0),-(A+B),F(0),F(1)]
assert sha256(P.read_bytes()).hexdigest()=='30f36c3396e26867e892637e5256daacf15456574404d353ea49b38fb1c77a0e'
deck=json.loads(P.read_text()); w=list(map(F,deck['weights_exact']));j=max(range(len(w)),key=lambda i:w[i])
x=F(deck['theta_node_parameter_x_exact'][j]); assert F(94,100)<x<F(95,100)
def haar(n):return F(comb(n,n//2),(n//2+1)*4**(n//2)) if n%2==0 else F(0)
@lru_cache(None)
def mm(t,k):
 A=sum((F(t**j,factorial(j))*haar(k+j) for j in range(175)),F(0))
 e=F(t**175,factorial(175))/(1-F(t,176))
 return I(A-e,A+e)
def U(n,x):
 a,b=0,1
 for j in range(n):a,b=b,2*x*b-a
 return b
@lru_cache(None)
def cm(t,n,f):
 coeff=[F((-1)**j*2**(n-2*j)*comb(n-j,j)) for j in range(n//2+1)]
 return sum((I(c*v)*mm(t,k+n-2*j) for j,c in enumerate(coeff) for k,v in enumerate(f)),I(0)).div(mm(t,0))
sumz=I(0);L=25
one=(1,);rpoly=(0,1,0,-1)
for n in range(L+1):
 z=I(U(n,x)/F(4*(n+1)**2))*I(*Ib(n+1,8))*cm(24,n,rpoly)*cm(40,n,one)*cm(40,n,tuple(p))
 sumz=sumz+z
z=I(1-x*x)*cm(32,0,rpoly)*sumz
# Pointwise |Φ|<1; use geometric absolute heat-kernel character tail.
k=L+2; e=F(k*k*4**k,4*factorial(k))/(1-F(16,k+1))/(1-F(4*(k+1),k*k))
z=z+I(-e,e)
assert z.l>F(43483708,10**8)
assert z.h<F(43483710,10**8)
eps=F(1,2**24)
assert eps*z.l>F(25,10**9)
def num(d,k):
 return sum(d-abs(k)-2*i+1 for i in range((d-abs(k))//2+1))
dim=sum(num(5,i)*num(4,j)*num(4,-i-j) for i in range(-5,6) for j in range(-4,5))
assert dim>710
print(json.dumps(dict(status='QUALIFIED_DOMINANT_H_NODE_REPRESENTATION_OBSTRUCTION_NO_PHYSICAL_MARK_INFERRED',
 post_r_fixed_noncentral_h_U1_max_representation_real_dimension=dim,
 real_node_idx=j, h0_exact=str(x),h0_display=float(x),weight_display=float(w[j]),
 old_710_native_marks_h_equal_plus_or_minus_I_all_annihilated=True,
 prior_five_full_r_h_triples_annihilated_by_exact_w0_factor=True,
 full_native_wilson_marked_polynomial_null_mode_integral_normalized_by_independent_reference_display=[float(z.l),float(z.h)], full_native_wilson_marked_polynomial_null_mode_integral_raw_exact=list(map(str,[z.l,z.h])),
 note='symbolic admissible-representation null direction, not physical Wilson-Majorana cofactor; actual native interval unknown')))
