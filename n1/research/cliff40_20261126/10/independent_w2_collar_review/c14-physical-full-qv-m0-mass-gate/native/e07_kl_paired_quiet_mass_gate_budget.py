from pathlib import Path
from fractions import Fraction as F
from math import isqrt
from hashlib import sha256
import json
def d(t):s,m,e,_=t;return (1-2*s)*F(m)*F(2)**e
def iv(t):return tuple(map(d,t))
def U(t):return iv(t)[1]
def get(name):p=Path(name);return json.loads(p.read_text())
def sr(x):q=10**14;return F(isqrt((x*q*q).numerator//(x*q*q).denominator)+1,q)
nF='e07_kl_paired_quiet_receiver_final_gate.json'
gF='e07_kl_wide_x_macro_q8_global_paired_quiet_constants.json'
rF='e07_kl_paired_quiet_invariant_roster.json'
wF='e07_kl_paired_quiet_wilson_moments.json'
qF='e07_kl_wide_x_macro_q8_global_wrad_moments.json'
pF='e07_kl_wide_x_complete_r_radial_rule.json'
import sys
full='--full-Q' in sys.argv
cF='e07_kl_paired_quiet_cap_restore_gate.json'
c0=get(cF) if full else None
n0=F(c0['normalized_N'][0] if full else get(nF)['N'][0]); m=F(1,41472); h=F('1e-8')
T=get(gF)
K=F('.469');S=F('.200');P=F('.115');O=F('.087');SP=F('.107');SO=F('.310');PL=F('.296')
for k,u in (('strong_free_K',K),('strong_free_G_P_sq',S),('p_free_G_P_sq',P),('root_free_G_P_sq',O),('p_to_strong',SP),('root_to_strong',SO),('p_local',PL)):
 assert U(T[k])<u
assert U(T['C_x_sq'])<F('5.000001') and U(T['C_r_sq'])<F('7.000001') and U(T['B_p_unit_sq'])<F('1.000000000001')
C=F('1.192')*F('1.000000000001')
dr=F('.004002')
ps=U(get(pF)['p_a'])/(1-F('2e-6'))
qt=F('.00000025')
qb=[F(3,5),F(4,5),(1-qt*qt)/(1+qt*qt)]
eq=[2*sr(1-b*b)for b in qb]
M=F(c0['whole_wilson_mass'][0]) if full else iv(get(wF)['M'])[0]
qa=[b*b for b in qb]; qmom=list(map(iv,get(qF)['H']))
def signed_w(j):
 a=qa[j];b,c=[x for i,x in enumerate(qa)if i!=j]
 z=[b*c,-(b+c),F(1)]
 t=(sum(min(q*l,q*h)for q,(l,h)in zip(z,qmom)),sum(max(q*l,q*h)for q,(l,h)in zip(z,qmom)))
 return max(map(abs,t))/abs((a-b)*(a-c))
qW=list(map(signed_w,range(3)))
R=get(rF)['rows']
def normalized(k):return max(map(abs,iv(k['weight'])))/M
W=[max(abs(F(x))for x in v)/M for v in c0['whole_projection_weights']] if full else list(map(normalized,R))
pairQ=[[2*sr(1-F(k[s][0])**2)for s in ('U','V')]for k in R]
def bounds(z,es):
 a=1-2*z
 ls,lp,lo=(sr(x)/a for x in (S,P,O))
 cs=K+z*S/a
 cp=SP+z*sr(S)*lp;co=SO+z*sr(S)*lo
 E=max(es)
 if cs*E>=1:return None
 bs=E/(1-cs*E)
 js=2/a+ls*ls*bs
 if dr*js>=1:return None
 bw=dr/(1-js*dr);p0=lp+ls*bs*cp;o0=lo+ls*bs*co
 jp,jo=p0/(1-js*dr),o0/(1-js*dr)
 jl=PL+z*P/a+bs*cp*cp+bw*p0*p0
 # Four strong rank8 terms (q,x,Q,V) with literal singular-update maxima.
 Pf=(1+js*dr)**8
 for e in es:Pf*=(1+cs*e)**4
 return Pf*(8*jl*C*jo+2*C*jp*jo)*ps
def bound(z):
 a=F(0)
 for p,v in zip(pairQ,W):
  for e,u in zip(eq,qW):
   b=bounds(z,p+[e,F('1.06')])
   if b is None:return None
   a+=v*u*b
 return a
V=[]
for j in range(1,120):
 R0=F(j,1000);B=bound(R0)
 if B:V.append((R0,B))
# Contour remainder for nodes all in |m_i|<=2h, any degree n.
def rem(n,R0,B):return B*R0/(R0-m)*((m+2*h)/(R0-2*h))**(n+1)
E={n:min((rem(n,R0,B),R0,B)for R0,B in V)for n in range(1,5)}
Tay=min((B*m/(R0-m),R0,B)for R0,B in V)
rD=F(1,41472);a=1-2*rD;cs=K+rD*S/a
bs=2/(1-2*cs);js=2/a+(S/a**2)*bs
bw=dr/(1-js*dr)
# Pf derivative bound separately for strong rank32 and weak rank16.
Dl=rD*(16*S/a**2*bs+8*js**2*bw)
assert Dl<F('.003')
print('exact N lower / target uniform real slope threshold',float(n0),float(n0/m))
print('best constants-only holomorphic variation,R,M',*[float(x)for x in Tay])
print('physical p/r/q/x/Q/V original full D log mass drift maximum',float(Dl))
for n,(e,r,b) in E.items():
 print('degree',n,'remainder,R,M, available budget',*[float(x)for x in (e,r,b,n0-e)])
print('four sigma strongest signed q cubature rows, pair l1, exact actual inputs')
assert Tay[0]>n0 and E[3][0]>n0>E[4][0]
Pth=Path(__file__)
out=dict(scope='pair quiet actual 19 full m0 rank receipt; same exact integrated shared Q,V law; sufficient complex perturbation guard, no new signed mass observable',N_lower=str(n0),direct_mass_slope_threshold=str(n0/m),analytic_variation_M0_only=list(map(str,Tay)),D_log_transport=str(Dl),degree_bounds={str(n):list(map(str,v))for n,v in E.items()},necessary_remaining_variation_for_degree4=str(n0-E[4][0]),pins={p:sha256(Path(p).read_bytes()).hexdigest()for p in (Pth.name,nF,gF,rF,wF,qF,pF)+((cF,) if full else ())})
Path('e07_kl_paired_quiet_mass_gate_budget'+('_fullQ' if full else '')+'.json').write_text(json.dumps(out,indent=2)+'\n')
