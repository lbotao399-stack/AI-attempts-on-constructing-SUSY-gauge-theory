from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
from opposite import Ib
from math import factorial
P=Path('fifth-mode-majorant.json')
assert sha256(P.read_bytes()).hexdigest()=='728e01ce113d922c7b4bd31a6212f34d74e5ba6e76b2a5be3c667d1f6f7b6504'
# Exact directed ceilings on Pf mark amplitude from certified 60-port object:
# amplitude 0.078 and independent-scalar-tilt E|qvec||rvec|<0.11.
from check import moments
q0=1-moments(24)[2,0].l;r0=1-moments(32)[2,0].l
assert q0*r0<F(11,100)**2
import contextlib,io,runpy
f=Path('fifth-mode-majorant.py')
assert sha256(f.read_bytes()).hexdigest()=='6b2577251f38a6c0125b10d4a7857e1218d9e349ae2f34cb6f4157a8c9192001'
with contextlib.redirect_stdout(io.StringIO()): z=runpy.run_path(str(f),run_name='__main__')
assert z['eye']<F(78,1000)
C=F(78,1000)*F(11,100)
def bound(L):
 # sum_{n>L} (n+1)^2/4 * I_(n+1)(8).
 # I_j(8) <= (4^j/j!) /(1-16/(j+1)), valid j+1>16.
 j=L+2
 a=F(j*j*4**j,4*factorial(j))/(1-F(16,j+1))
 R=F(4*(j+1),j*j)
 return C*a/(1-R)
assert all(bound(L+1)<bound(L) for L in range(18,40))
cuts={}
for q in (9,11,13,15):
 L=next(n for n in range(18,45) if bound(n)<F(1,10**q))
 cuts[q]=dict(kernel_cut=L,polynomial_degree=L+4,positive_gauss_nodes=(L+6)//2,
             uniform_raw_error_upper_display=float(bound(L)))
# Purely logical counterfunctions, not physical fields. Same raw +/- pins,
# Taylor curvature/rotation/conjugation, no high bands; opposite wide-band signs.
N=F(3,10**6); S=F(0); A=F(1,2048)
B=F(2)
# g_±(cos t)=N(1+cos t)/2 ± B(1-cos(4t)), degree 4.
assert 16*B+N/2<1495
def one_minus_cos_lb(x):return x*x/2-x**4/24
assert B*one_minus_cos_lb(4*A)>N
a=F(1,20480);assert N*(1-a*a/4)-B*(4*a)**2/2>0
# Full known raw +/- I anchor records.
f=Path('allw-block00-integrate.json')
assert sha256(f.read_bytes()).hexdigest()=='2d3ddbe2ce9b3e831b7e97dc528184f77ae20c39e556f50cf60c5500fc646cfd'
l,u=map(F,json.loads(f.read_text())['full_710_raw_exact']);assert l<N<u
f=Path('fifth-minus-integrate.jsonl')
assert sha256(f.read_bytes()).hexdigest()=='3cd5e217a8aecddacb77de96ecf22b4737ac4789632d9a913a7d9bb7c5a4decc'
a=json.loads(f.read_text().splitlines()[-1]); l,u=map(F,a['raw_postr_and_all_other_active_integrations_exact']);assert l<S<u
print(json.dumps(dict(status='FIFTH_COMPLETE_OUTER_ANGLE_CERTIFIABLE_FINITE_COMPLEMENT_REDUCTION_NO_SIGN',raw_finite_cut=cuts,
 requested_10x_radians=str(A),anchor_only_negative_witness_upper=float(N-B*one_minus_cos_lb(4*A)),
 anchor_only_positive_witness_lower=float(N*(1-A*A/4)),south_raw_anchor_scope=list(a))))
