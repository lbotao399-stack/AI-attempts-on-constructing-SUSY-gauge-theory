from sign import *
from receiver import w
import numpy as np,json
# Exact spin entries of native matrices, not floating sums with uncertain inputs.
G=w.GAMMA
S=np.einsum('ij,jk,kl->il',G[0],G[1],G[2],optimize=False)
Sd=S.conj().T
mul=lambda X,Y:np.einsum('ij,jk->ik',X,Y,optimize=False)
assert np.array_equal(mul(S,Sd),np.eye(4))
for i,M in enumerate(G):
 assert np.array_equal(mul(mul(S,M),Sd),(-1 if i==3 else 1)*M)
assert all(link(refl(x,2),1)==-link(x,1) for x in ix)
assert refl((0,0,0),2)==(0,0,0) and refl((1,0,0),2)==(1,0,0)
links=sum(link(x,1)!=0 for x in ix)*3
R=12*links
assert links==24 and R==288
# Bound inverse of unit-q bare free port, after tiny temporal perturbation, then even anchor.
free_invs=F(6)+F(72)/F('.968')
neighborD=F(4,10**6)
evenD=16*t0*t0
Nc=free_invs/(1-free_invs*(neighborD+evenD))
assert Nc<82
eps=82*8*t0
pf=R*eps**2/(1-eps**2)
Lweight=pf+action
# For |u|<=L, |e^u-1|<=L/(1-L).
rel=Lweight/(1-Lweight)
assert rel<F('1.25e-6')
# Full native cap each field perturb: whole signed half-dimensional log-det.
full_rank_half=6*N**4
u=400*16*delta
drift_pf=2*full_rank_half*u/(1-u)
drift_sw=2*8*(6*N**4)*4*delta
Lb=Lweight+drift_pf+drift_sw
merr=2*10**9*delta/(Mmin-10**9*delta)
paired=(Lb+merr)/(1-Lb)
assert paired<F('1.26e-6')
print(json.dumps(dict(native_changed_links=links,rank_difference_upper=R,odd_reflection_logdet_exact=True,common_unnormalized_pf_log_ratio_abs_upper=float(pf),true_signed_Wilson_plus_Pf_log_ratio_abs_upper=float(Lweight),center_pointwise_relative_pair_error_upper=float(rel),haar_matched_caps_relative_pair_error_upper=float(paired),real_same_first_weak_mask_preserved=True,bulk_unpaired_integral_measured=False),indent=2))
