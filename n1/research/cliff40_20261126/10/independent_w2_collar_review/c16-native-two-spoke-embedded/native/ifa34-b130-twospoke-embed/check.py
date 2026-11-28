import sys,json,contextlib,io
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
sys.set_int_max_str_digits(100000)
p=Path('ifa34-b130-remainder/check.py');G={'__file__':str(p)}
with contextlib.redirect_stdout(io.StringIO()):exec(p.read_text(),G)
g=G['g'];pm=G['p']; free=G['free']; co=g['co'];nb=g['nb']
casepath=Path('ifa34-b130-12mark-xcap/receipt.json');data=json.loads(casepath.read_text())
oldprim=pm['allprim']; oldN=len(oldprim); assert oldN==874
m=12; add=g['a'];sub=g['sub'];mul=g['m'];div=g['d'];sc=g['scalar']; pair=pm['E']['pair']
I=lambda z:(Q(z),Q(z))
pose=[(Q(3,5),0,0,Q(4,5)),(Q(5,13),Q(12,13),0,0)]
basepack=[I(1)]+[I(0)]*5
own=set()
for qi,P0 in zip(sorted(free),pose):
 # Native 3 old unmarked local spokes and new fourth unmarked spoke.
 assert sum(qi in e for e in oldprim)==3 and not any(qi in e and co(*e)[1]for e in oldprim)
 typ,u=G['inc'][qi][0];assert typ=='even'
 V=G['B'][typ,u][0]; assert len(V)==2 and qi in V
 assert all(co(u,x)==(1,0)for x in nb(u))
 own|={tuple(sorted((u,x)))for x in nb(u)}
 c=g['A'][qi]
 arg=sum((6*int(i==0)+c[i]+P0[i])**2 for i in range(4))
 z,k=g['F'](arg),sc(g['F'](arg,1),2*arg)
 basepack=pair(basepack,[z,k]+[I(0)]*4)
assert own.isdisjoint(oldprim) and len(own)==16
assert not any(set(e)==free for e in oldprim|own)
# Reopen both actual new evens at a reference anchor, with the genuine tilted
# even measure at their cap centres. Given all hidden primitives the two cap
# conditionals are exact and independent (not their marginal).
r=Q(1,320)
# Directional delta second moment <= r²/3; exponential tilt ratios ≤ 1/(1-8r).
sig2=r*r/(3*(1-8*r))
grad=r*r/2+4*r*r/(3*(1-4*r)**2)
# |E_f δ| <= |E δ|/Q(f) + |E δ(e^x-1)|/Q(f)
# numerator of raw mean term is <=r²/2; Q(f)>=1-4r.
grad=r*r/(2*(1-4*r))+4*r*r/(3*(1-4*r)**2)
ell=2*grad
tau=2*(grad+4*sig2)
e=ell/(1-ell);rho=2*ell/(1-2*ell)
N=oldN+16
def upperroot(a):
 assert a>=0
 D=10**10;b=a*D*D
 return Q(isqrt(b.numerator//b.denominator)+1,D)
rows=[]
for it in data['results']:
 if not (it['xB_radius']=='1/1600' and it['prior_case'] in [10,11]):continue
 old=[tuple(map(Q,q))for q in it['raw_exact']]
 boot=pair(old,basepack); Z,K,S,KS,U,T=[div(q,boot[0])for q in boot]
 # original base heat B restricted to [-874,874]; reference even laws independent.
 # On B>=410, |B-642|<=232; tail Pr_1(B<410)<=e^410/Z0<2^-20.
 assert old[0][0]>Q(11,4)**430 and oldN==874
 sdB=upperroot(Q(232**2)+Q(1516**2,2**20)+128)
 am=max(map(abs,S));A2=U[1]+m
 assert 0<A2<3 and U[1]<0
 sA=upperroot(A2)
 # E L<=E U<0, and |L|<=m; E(A-a)^2≤E A².
 sL=upperroot(m*m-U[1]**2)
 ssq=(m+am)*sA
 sH=sL+ssq
 sF=sL+2*ssq+2*am*sA
 D0=max(map(abs,sub(KS,mul(S,K))))
 shiftA=rho*sA
 shiftD=rho*(sA+sA*sdB)+rho*rho*sA*sdB+(1+rho)*sA*tau
 cost=rho*sF+(rho+rho*rho)*sH*sdB+(1+rho)*sH*tau+2*shiftA*(D0+shiftD)
 J=Q(it['bound_exact'])+cost
 assert J<0
 # Same one partition, native anchored even correction is not normalized away in the raw tape.
 u=m+m*m; uk=m+2*m*m; de=(1+e)*tau
 pad=[e,N*e+de,m*e,m*((N+1)*e+de),u*e,(N*u+uk)*e+u*de]
 zupper=boot[0][1]
 raw=[(x-w*zupper,y+w*zupper)for (x,y),w in zip(boot,pad)]
 assert raw[0][0]>0
 rows.append(dict(boundary_radii=it['previous_radii']+[it['xB_radius']],J_upper=float(J),J_upper_exact=str(J),base_J_upper=it['new_J_upper'],J_transport_cost=float(cost),E_heat_shift_about_anchor_bound=float(rho*sdB+tau),score_sd_upper=[float(v)for v in [sA,sL,sH,sF,sdB]],raw_exact=[list(map(str,P))for P in raw]))
assert len(rows)==2
print(json.dumps(dict(whole_old_factor_count=181,new_original_even_factor_count=2,full_factor_count=183,primitive_count=N,marks=m,conditional_new_B_neighbors=pose,conditioned_outer_B_811_not_included=True,normalized_ratio_rho=str(rho),normalized_ratio_rho_approx=float(rho),added_heat_residual_tau=str(tau),added_heat_residual_approx=float(tau),rows=rows,source_sha={str(z):sha256(z.read_bytes()).hexdigest()for z in [p,casepath]}),indent=2,default=str))
