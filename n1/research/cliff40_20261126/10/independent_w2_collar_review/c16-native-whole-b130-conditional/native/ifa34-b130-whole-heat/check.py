import json,sys,io,contextlib
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from collections import defaultdict,Counter
from math import isqrt
sys.set_int_max_str_digits(100000)
p=Path('ifa34-b130-remainder/check.py');G={'__file__':str(p)}
with contextlib.redirect_stdout(io.StringIO()):exec(p.read_text(),G)
g=G['g']; B=G['B'];rest=G['rest']; Vs=G['Vs'];free=G['free'];frozen=G['frozen']
Z=Vs(B,rest)-(free|frozen)
a0={q:(Q(1),0,0,0) for q in frozen};a0.update({q:g['A'][q] for q in free})
assert len(Z)==116 and len(a0)==9
co=g['co']; nb=g['nb'];nF=g['F']; a=g['a'];d=g['d'];sc=g['scalar']
def sqrtup(q,D=10**12):
 b=q*D*D;return Q(isqrt(b.numerator//b.denominator)+1,D)
def sqrtlo(q,D=10**12):
 b=q*D*D;return Q(isqrt(b.numerator//b.denominator),D)
def Fmean(y):
 return sc(d(nF(y,1),nF(y)),2*y)
def Fvar(y):
 return a(sc(d(nF(y,2),nF(y)),4*y*y),Fmean(y))
rows=[];bt=defaultdict(lambda:[Q(0)]*4)
total_lo=Q(0);total_hi=Q(0);var=Q(0);bconst=Q(0)
for typ,t in sorted(rest):
 S=B[typ,t][0];dyn=S&Z
 if typ=='bond':
  c,m=co(*t);assert m==0 and len(dyn)<=1
  vals=tuple(next((a0[q]for q in t if q in a0),(Q(1),0,0,0)))
  if dyn:
   j=next(iter(dyn));bt[j]=[x+c*y for x,y in zip(bt[j],vals)]
  else:
   a1,b1=[a0.get(x,(Q(1),0,0,0))for x in t];bconst+=c*sum(i*j for i,j in zip(a1,b1))
  continue
 h=[Q(0)]*4
 for v in nb(t):
  if v in dyn:continue
  k,m=co(t,v);assert m==0
  A=a0.get(v,(Q(1),0,0,0))
  h=[x+k*y for x,y in zip(h,A)]
 D=sum(x*x for x in h);k=len(dyn)
 c=min(Q(8),sqrtup(D)) if k else Q(0)
 if k:
  lo=max(0,sqrtlo(D)-k)**2;hi=min(8,c+k)**2
 else:lo=hi=D
 low=Fmean(lo)[0];high=Fmean(hi)[1]
 # Conditional even heat a|U has magnitude ≤ sqrt(hi), variance ≤hi.
 # Radius law actual mean μ belongs monotone interval; use crude unconditional square.
 var+=hi
 total_lo+=low;total_hi+=high
 rows.append((k,D,low,high))
bare_span=sum(sqrtup(sum(z*z for z in H))for H in bt.values())
L=total_lo+bconst-bare_span;U=total_hi+bconst+bare_span
sigR=sqrtup((U-L)**2/4+var)
# Use the entire correlated anchored remainder, not product of two spoke laws.
# Q(h) is reference-only, independent of the old hidden variables; remove it
# from the cap ratio to isolate the mixed log Hessian and avoid O(r) losses.
r=Q(1,320);v=r*r/(3*(1-8*r))
ell=6*v
rho=2*ell/(1-2*ell)
tau=ell*(2+8*r)
qb=r*r/2+r*r/(6*(1-r))
# Each Q(h) in [1-qb,1+qb], reference tilting ratio bounded by ratio^2.
gQ=(1+qb)**2/(1-qb)**2
sdR=sqrtup(gQ*((U-L)**2/4+var))+2*r
sdOld=sqrtup(Q(232**2)+Q(1516**2,2**20))
sdB=sqrtup(sdR**2+sdOld**2)
M=12
xcap=Path('ifa34-b130-12mark-xcap/receipt.json')
case=json.loads(xcap.read_text())
add,sub,mul,div=[g[z] for z in ['a','sub','m','d']]
out=[]
for it in case['results']:
 if it['prior_case'] not in [10,11] or it['xB_radius']!='1/1600':continue
 old=[tuple(map(Q,u))for u in it['raw_exact']]
 assert old[0][0]>Q(11,4)**430
 Nold=874
 k,s,m,u,t=[div(z,old[0])for z in old[1:]]
 sa=sqrtup(u[1]+M)
 sl=sqrtup(M*M-u[1]**2)
 a0=max(map(abs,s)); assert u[1]<0
 ssq=(M+a0)*sa
 sh=sl+ssq
 sf=sl+2*ssq+2*a0*sa
 D0=max(map(abs,sub(m,mul(s,k))))
 deltaD=(rho+rho*rho)*sa*sdB+rho*sa+(1+rho)*sa*tau
 lift=rho*sf+(rho+rho*rho)*sh*sdB+(1+rho)*sh*tau+2*rho*sa*(D0+deltaD)
 out.append(dict(prior_case=it['prior_case'],prior_radii=it['previous_radii']+[it['xB_radius']],base_J_upper=it['new_J_upper'],total_cost_approx=float(lift),whole_B130_J_upper_exact=str(Q(it['bound_exact'])+lift),whole_B130_J_upper_approx=float(Q(it['bound_exact'])+lift),scoped_183_plus_rest_811='native 181+813 original factors = 994',source_free_heat_added_subset='all 813 B130 factors',passes=Q(it['bound_exact'])+lift<0))
assert out[-1]['passes']
ident=json.loads(Path('ifa34-b130-harmonic/joint-receipt.json').read_text())['exterior']['identity_controls']
assert set(map(tuple,ident))==frozen
result=dict(B130_completed_factors=len(rest),B130_remainder_exact_primitives=len(G['prim']),global_scope=dict(factors=181+len(rest),primitives=874+len(G['prim']),original_native_marks=12,fixed_B_anchor_positions=sorted(frozen),missing_W_marks=G['wa'],unowned_A34=True),whole_R_heat_range_exact=[str(L),str(U)],conditioned_even_variance_bound=str(var),new_joint_sigma_B=float(sdB),density_rho=float(rho),heat_offset_tau=float(tau),rows=out,raw_scale='normalized mixed log derivative only; no absolute integrated outside normalizer Z_R exported',source_sha={str(z):sha256(z.read_bytes()).hexdigest()for z in [p,xcap]})
print(json.dumps(result,indent=2))
