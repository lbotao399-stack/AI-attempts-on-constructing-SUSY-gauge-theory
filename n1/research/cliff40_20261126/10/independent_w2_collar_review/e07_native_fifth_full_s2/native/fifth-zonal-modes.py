import json
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from mpmath import iv
from check import I as D
f=Path('fifth-full-mark-triples.jsonl')
assert sha256(f.read_bytes()).hexdigest()=='330a123fa8b7073c298b81b69d1c022658ed3981b5093a4c165d182568902762'
iv.dps=50;I=iv.mpf
def cv(x):
 x=F(x);return I(x.numerator)/x.denominator
def exact(x):
 z,m,e,b=x._mpi_[0];return F((-1)**z*m)*F(2)**e
def Dv(x):return D(exact(x.a),exact(x.b))
def times(q,p):
 a,b,c,d=q;x,y,z,t=p
 return [a*x-b*y-c*z-d*t,a*y+b*x+c*t-d*z,a*z-b*t+c*x+d*y,a*t+b*z-c*y+d*x]
def bes(n,k):
 z=k/2; a=z**n
 for j in range(1,n+1):a/=j
 out=I(0)
 for j in range(96):
  out+=a;a*=z*z/((j+1)*(j+n+1))
 tail=a/(1-z*z/(97*(97+n)))
 return out+I([0,tail.b])
def fromd(p):return D(F(p[0]),F(p[1]))
def display(p):return [float(p.l),float(p.h)]
for s in f.read_text().splitlines():
 a=json.loads(s);dd=a['physical_qs_numerators_den16']
 x,v,y,b,d=map(lambda j:cv(F(j,16)),dd)
 qa=iv.sqrt(1-x*x-v*v);ca=iv.sqrt((1-x*x-v*v)*(1-y*y-b*b)-d*d)
 q=[x,v,qa,I(0)];s=[y,b,a['c_branch']*ca/qa,d/qa]
 z,t=map(lambda m:cv(F(m)),a['w_rational_pair'])
 w=[z,t,I(0),I(0)]
 H=times(times([q[0],-q[1],-q[2],-q[3]],w),s);H[0]+=3
 rho=iv.sqrt(sum(x*x for x in H));k=8*rho
 r=[Dv(bes(n+1,k)/bes(1,k))*D(n+1) for n in (0,2,4)]
 vals=[fromd(x) for x in a['mark_radial_averaged3_exact']]
 v0,vh,v1=vals
 C=(v1+D(-4)*vh+D(3)*v0)*D(F(1,12))
 A=vh+C;B=vh+D(2)*C+D(-1)*v0
 m=[A,B,C]
 parts=[x*y for x,y in zip(m,r)]
 same=sum(parts,D(0));old=fromd(a['full_conditional_r_h_marked_raw_exact'])
 assert max(same.l,old.l)<=min(same.h,old.h)
 print(json.dumps(dict(status='ACTUAL_THREE_ZONAL_MARKED_R_H_EQUIVALENT_COMPOSITION',case=a['original_bank_idx'],
 p0_p2_p4_along_true_H_display=list(map(display,m)),kappa_U_n_moments_display=list(map(display,r)),
 three_signed_contributions_display=list(map(display,parts)),sum_display=display(same),
 other_exact_polar_cubature_interval_display=display(old),overlap=True,
 q_s_w_surface_not_integrated=True)))
