from fractions import Fraction as F
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
E={}
f=Path('e07_kl_two_source_link_holdout.py')
exec(f.read_text().split("base='e07_kl_b_extended")[0],E)
tree=set(E['G']['tree'])
p=((0,1,0,0),2); r=((3,1,0,0),2); x=((4,3,2,2),3)
q,b,c=(E[k]for k in ('q','b','c'));e=((5,0,0,1),0)
edges={(v,d)for v in product(range(6),repeat=4)for d in range(4)}
assert len(edges)==5184 and len(tree)==1295
assert len({p,r,x,q,b,c,e})==7 and not ({p,r,x,q,b,c,e}&tree)
# q replaced by w and x is complete. 3887 cap axes excluding w.
A=edges-tree-{q,x}
assert len(A)==3887
# The old odd and cosh allowances share the original repaired-mark mass unit.
odd=F('3.06971e-18'); even=F('2.56322e-24')
# Illustrative gating target only; frozen center is NOT a certified integral.
tol=F('7.79e-18')-odd-even
rho=F('1e-9')
# A cap written V=(cos(theta), sin(theta) n), n uniform. theta<=rho/
# sqrt(1-rho^2/4). Relative radial moment E theta^2 <=3/5 theta_max^2:
# sin(theta)^2/theta^2 is decreasing on [0,pi); rearrange against theta^2 dtheta.
mom=F(3,5)*rho*rho/(1-rho*rho/4)
term=mom/2
# Derivatives of the paired numerator using combined same-law scaling,
# not independently normalized positive/negative chart values.
sum_budget=tol/term
avg_budget=sum_budget/len(A)
assert F('15.7342')<sum_budget<F('15.7344')
assert F('.004047')<avg_budget<F('.004049')
src='e07_kl_wide_x_r_even_reduction.json'
d=dict(scope='conditional central cap cancellation; no signed measurement',
native_geometry_sha256=sha256(f.read_bytes()).hexdigest(),r_even_receipt_sha256=sha256(Path(src).read_bytes()).hexdigest(),
central_cap_count=len(A),b_c_e_tau=(b,c,e),
Etheta2_upper=str(mom),cap_half_moment=float(term),budget_example=float(tol),
sum_directional_second_norm_required=float(sum_budget),mean_directional_second_norm_required=float(avg_budget),
unknown=['directed even cofactor at all mass/physical w','weighted native second derivative sum below example threshold'])
Path('e07_kl_wide_x_even_cap_transport.json').write_text(json.dumps(d,indent=2)+'\n')
print(d)
