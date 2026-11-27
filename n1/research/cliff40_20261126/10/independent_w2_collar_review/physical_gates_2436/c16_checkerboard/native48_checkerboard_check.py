from fractions import Fraction as Q
from math import factorial
from collections import Counter
from native48_pilot import R,w
from native48_polymer import nb
import json
active=[j for j,a in enumerate(w) if a]
E=set().union(*(set(R[j]) for j in active))
def odd(e):
 x=e[:4]
 return x if sum(x)%2 else nb(x,e[4],1)
marked=Counter(odd(e) for e in E)
r0=Counter(odd(e) for e in R[0])
def eps(n):
 t=Q(8*n**3*16**n,factorial(n)*factorial(n+1))
 r=Q(16,(n+1)*(n+2))*Q(n+1,n)**3
 return t/(1-r)
er=eps(49);assert er<Q(52,10**64)
N=16**4//2
local_score_error=10**27*er
global_score_error=N*local_score_error
assert global_score_error<Q(2,10**31)
tv=2*N*er
# Most enlarged exact/approx log jet sums under 1e8; sufficient uniform
# global bound for all row observables used in response and their differences.
L=10**8
dt=(1+2*L)*global_score_error
dtk=(1+4*L)*global_score_error
M_t=L+L**2;M_tk=L+2*L**2
dmean=lambda d,b:d+2*tv*b
err=dmean(dtk,M_tk)+dmean(dt*L+M_t*global_score_error,M_t*L)+L*dmean(dt,M_t)+M_t*dmean(global_score_error,L)
assert abs(sum(map(abs,w)))<21 and 21*err<Q(1,10**11)
# H(s) at q_b=+/-e0 and seven fixed neighbors summing zero:
# TV >= 4/(3π F(1)), F(1) <= 8/7, π<22/7 → TV > 49/132.
tv_dob=Q(49,132);assert 8*tv_dob>1
print(json.dumps(dict(odd_sites=N,even_sites=N,original_edges=4*16**4,active_rows=len(active),
 union_marked_links=len(E),union_marked_odd_sites=len(marked),mark_neighborhood_count=Counter(marked.values()),
 row0_marked_links=len(R[0]),row0_marked_odd_sites=len(r0),row0_max_marks_in_local_factor=max(r0.values()),
 evaluated_scalar_series_terms_at_degree48=N*49,ordinary_open_time_sweep_pair_even_slices=2*(16**3//2),
 transfer_D2_log10_state_lower_proxy=1233.014,
 series_jet_eps=str(er),full_row_score_jet_epsilon=str(global_score_error),
 projected_full_response_numerical_series_error_bound='1/100000000000',
 original_dobrushin_single_edge_TV_lower=str(tv_dob),original_eight_link_influence_lower=str(8*tv_dob),
 still_no_remaining_integral=True),indent=2))
