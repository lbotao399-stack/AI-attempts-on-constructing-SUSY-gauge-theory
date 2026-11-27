from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from native48_polymer import neighbors,edge
from native48_nonflat import qsign
from native48_rational_gram_api import div
import json
D=Path(__file__).parent
A=json.loads((D/'native48_true_plaquette_channel.json').read_text())
B=json.loads((D/'native48_true_plaquette_opposite.json').read_text())
signA={tuple(x):v for x,v in A['support']}
signB={tuple(x):v for x,v in B['fixture']['fixed']}
V=set(signA); assert V==set(signB) and len(V)==50
core={(4,6,5,3),(5,5,5,3)}
O=set().union(*(set(neighbors(q)) for q in core)); assert len(O)==14
external={o for q in V for o in neighbors(q)}-O
def sig(o,q):
 e=edge(o,q)[0];return qsign(e[:4],e[4],0,1)
# Outside couplings correct for actual variable overlap and true native signs.
budget=0; fac=Counter()
for o in external:
 S=set(neighbors(o))&V
 u,v=(sum(sig(o,q)*d[q] for q in S) for d in (signA,signB))
 budget+=abs(u-v)
 fac[u,v,len(S)]+=1
assert len(external)==126 and budget==202
flips={q for q in V if signA[q]!=signB[q]}
eta=Q(96,10**6); M=112+eta
ep=Q(B['response_tail'])/10**7
P=[tuple(map(Q,x)) for x in A['raw']]
N=[tuple(map(Q,x)) for x in B['raw_trunc']]
TP=div(P[2],P[0]); TN=div(N[2],N[0])
RP=div(P[1],P[0]); RN=div(N[1],N[0])
w=Q(3,2)*eta
TP=(TP[0]-w,TP[1]+w);TN=(TN[0]-3*ep-w,TN[1]+3*ep+w)
r=eta*(1+M)
RP=(RP[0]-r,RP[1]+r);RN=(RN[0]-126*ep-r,RN[1]+126*ep+r)
assert TP[0]>TN[1] and RP[1]-RN[0]<-51
mp=Q(94,1000); mn=Q(-673,1000)
score_shift=eta*(5+4*M)
assert Q(A['mixed_flow'][1])+score_shift<mp and Q(B['mixed_with_bound'][1])+score_shift<mn
sd_cond=200
assert Q(43,2)**2<50**2*Q(3,16)
certificate=Q(3,4)*mp+Q(1,4)*mn+w*sd_cond
assert certificate<-Q(689,10000)
density=div(N[0],P[0])
assert density[0]>10**14 and density[1]*(1+ep)**14<2*10**14
assert 10**14/Q(3**204)>Q(1,10**84) and 2*10**14*3**204<10**112
# Original 400 unique incident edges and normalized S^3 Haar cap upper r^3.
pmax=2*3**800*Q(1,10**900)
assert pmax<Q(1,10**517)
global_raw=(227+3*2*262144)*pmax
assert global_raw<Q(1,10**510)
def enc(v):return [str(x) for x in v]
print(json.dumps(dict(outside_odd_factors=len(external),flipped_exterior_spins=len(flips),
 signed_outer_field_amplitude_budget=budget,actual_factor_fields=[[list(k),n] for k,n in sorted(fac.items())],
 union_anti_to_positive_odds_conservative=['1e-84','1e112'],
 mass_union_bound='1e-517',whole_centered_score_union_leverage_bound='1e-510',
 anchored_anti_core_to_positive_core_normalizer=['1e14','2e14'],
 T_plus=list(map(float,TP)),T_minus=list(map(float,TN)),
 local_R_plus=list(map(float,RP)),local_R_minus=list(map(float,RN)),mixed_upper_by_cell=[str(mp),str(mn)],
 sufficient_p_negative=['1/4','3/4'],sufficient_centered_external_score_spectral_product_upper='43/2',
 sufficient_sd_total_score_each_cell=sd_cond,suffices_conditional_union_flow_upper=str(certificate),
 actual_spectral_conditions_not_verified=True,complete_row_not_claimed=True),indent=2))
