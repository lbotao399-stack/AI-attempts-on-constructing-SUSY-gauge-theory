import json,sys,io,contextlib
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
sys.set_int_max_str_digits(100000)
f=Path('ifa34-b130-harmonic/merge.py');p={'__file__':str(f)}
with contextlib.redirect_stdout(io.StringIO()):exec(f.read_text().split('out=[]')[0],p)
g,E,P=p['g'],p['E'],p['P']
Vs=lambda D,fs:set().union(*(D[k][0]for k in fs))
B={f:(set(V),m)for f,V,m in g['groups']['B']};A={f:(set(V),m)for f,V,m in g['groups']['A']}
old=set(p['previous'])|set(p['additions'])|p['zown'];aold=g['Jf']|g['nf']|E['extra']|set(E['new'])
rest=set(B)-old;assert len(rest)==813 and sum(B[k][1]for k in rest)==0
prim=set()
for k,t in rest:
 if k=='bond':prim.add(t)
 else:prim|={tuple(sorted((t,v)))for v in g['nb'](t)}
assert prim.isdisjoint(p['allprim']) and not any(g['co'](*e)[1]for e in prim)
I=Vs(B,rest)&(Vs(B,old)|Vs(A,aold));vary=g['allcent']|{E['p'],E['newq'],p['j'],P['x']}
free=I&vary;frozen=I-free
assert free=={(5,3,8,3),(9,3,8,3)} and len(frozen)==7
inc={v:[x for x in sorted(rest)if v in B[x][0]]for v in sorted(free)}
assert all(len(z)==1 for z in inc.values())
assert all(sum(v in e for e in prim)==1 for v in free)
assert all(g['co'](*e)==(1,0)for e in prim if set(e)&free)
assert len(Vs(B,rest)-I)==116
wa={str(t):m for t,V,m in g['groups']['W'] if m}
assert sum(wa.values())==3
# Exact worst base envelopes; the projected moment acceptance below does not require them.
rho=Q(1,79);d=Q(1,160); M=12; N0=874; N1=len(prim)
tau=d+rho*N1
cappath=Path('ifa34-b130-12mark-xcap/receipt.json')
R=json.loads(cappath.read_text())
cap=[t for t in R['results']if t['prior_case']==10 and t['xB_radius']=='1/1600'][0]
margin=-Q(cap['bound_exact']); assert margin>Q(113,100)
def gate(F,HB,H,B,A,AB,d0,T,hs,As):
 # rho times actual projected L1 centered channels; hs and As are uniform
 # half-ranges of E[H|X], E[A|X] respectively, for external thermal covariance.
 Hrho=rho*H;Brho=rho*B; ar=rho*A
 DD=d0+rho*(A+AB)+ar*Brho+As*T
 val=rho*(F+HB)+Hrho*Brho+hs*T+2*ar*DD
 return val
off=dict(F=Q(10),HB=Q(30),H=Q(3),B=Q(20),A=Q(1,10),AB=Q(5),d0=Q(3),T=Q(1,20),hs=Q(2),As=Q(1,4))
cost=gate(**off)
assert cost<Q(113,100)
print(json.dumps(dict(omitted_native_B_factors=len(rest),B_primitive_edges=N1,all_source_free=True,source_free_interior_odds=len(Vs(B,rest)-I),anchor_boundary=sorted(frozen),live_original_in_common_law=sorted(free),two_actual_spoke_star_owners=list(inc.items()),outside_three_W_marks=wa,filter_ratio_centered_rho_exact=str(rho),native_external_heat_oscillation_naive_offset_bound_exact=str(tau),naive_float=float(tau),strict_base_margin_approx=float(margin),sufficient_export_control=dict(rational_inputs={k:str(v)for k,v in off.items()},total_cost_exact=str(cost),total_cost_approx=float(cost),strict_remaining_margin_approx=float(margin-cost),status='hypothetical target bounds, not measured'),source_shas={str(s):sha256(s.read_bytes()).hexdigest()for s in [f,cappath]}),indent=2))
