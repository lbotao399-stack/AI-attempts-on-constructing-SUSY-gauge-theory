from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json
A=Path('e07_full_e_r_p_all_6_gate.json')
E=json.loads(A.read_text()); old_lo,old_hi=map(F,E['physical_sums']['all']['unscaled_common_pf_raw'])
wlo,whi=map(F,E['physical_sums']['w_Haar_cap_meas'])
rk=F('.003'); t=rk/(1-rk*rk/4)
Kd=1-2*F('.071'); hhi=F('.0064407164864')
wdiff=F('1e-7');lpw=4*F('.071')/Kd*2*wdiff/(1-F('.071')/Kd*2*wdiff)
lw=48*wdiff
pilo,pihi=F('3.14159265358979323846264338327950288'),F('3.14159265358979323846264338327950289')
# S3 radial Haar times real common k Wilson factor e^{-24||k-I||²}, normalized geometric Haar.
qlo=2*rk**3*(1-t*t/6)**2/(3*pihi)*(1-24*rk*rk);qhi=2*t**3/(3*pilo)
assert qhi>qlo>0
RP0=F('.00014');cum=F(0); cum_lin=F(0); dnw=F(0); rr=[]
for i in range(6):
 d=json.loads(Path(f'e07_quiet_outer_k_ports_{i}.json').read_text()); C=json.loads(Path(f'e07_full_e_r_p_{i}.json').read_text())
 assert d['k']==[[0,2,3,2],3]
 assert len(d['left_nodal_norms'])==len(C['rows'])==1296
 Ak,kA,kK=[F(str(d[j]))for j in ('Gamma_Ak','Gamma_kA','Gamma_kk')]
 b0=F(str(d['right_B0_norm_upper']))
 assert Ak<F('.031') and kA<F('.041') and kK<F('.015') and b0<F('3.82e-7')
 # Absolute rows transport under all actual e,p,r,w, not frozen p/r.
 Rt=b0+kA*2/Kd*RP0; chi=kK+kA*2/Kd*Ak
 mm=1/(1-2*chi*t); Rt1=Rt*mm; s=chi*mm
 kd1=8*s; kd2=16*(s+s*s)
 wfac=1/(1-lw-lpw)
 sk=F(0); lk=F(0)
 for row,ak in zip(C['rows'],d['left_nodal_norms']):
  wr,_,P,L,g = [F(str(v))for v in row]
  ak=F(str(ak))+F('2e-9'); L+=F('2e-9'); g+=F('2e-12'); P+=F('5e-8')
  assert ak<F('.00074')
  a=ak+L*2/Kd*Ak; a1=a*mm
  g0=g+L*2/Kd*RP0
  g1=2*a1*Rt1
  g2=(4+8*s)*a1*Rt1
  gal=g0+t*g1
  sk+=wr*P*wfac*(g2+2*kd1*g1+(kd2+kd1*kd1)*gal)/(1-kd1*t)
  lk+=wr*P*wfac*(g1+kd1*gal)/(1-kd1*t)
 W=F(C['raw_common'])/(1-F('2e-7'))
 cp=sk*t*t/2; cum+=W*cp*hhi; cum_lin+=W*lk*t*hhi
 dnw+=W*(F(C['P'])+F('5e-8'))*wfac/(1-kd1*t)
 rr.append(dict(case=i,positive_mass_gradient_local_rank8_log_bound=str(kd1),second_Q_nodalweighted=str(sk),cap_even_Q_wick_Pf_pad=str(cp)))
 print('original quiet k transported active p,r,e,w',i,'right',float(Rt),'local G',float(chi),'finite second derivative',float(sk),'pair cap pad',float(cp))
new_lo=old_lo-cum; new_hi=old_hi+cum
assert new_hi<0
# Integrate original true positive k and w Haar densities, not geometric equal-rank fake measure.
lo=new_lo*qhi*whi; hi=new_hi*qlo*wlo
norm_hi=new_hi/dnw
print('old raw upper',float(old_hi),'uniform new absolute correction',float(cum),'k-averaged uniform raw',float(new_lo),float(new_hi),'joint whole-cap integral',float(lo),float(hi),'physical conditional ratio upper',float(norm_hi))
print('k true Haar Wilson restricted mass',float(qlo),float(qhi))
def bounds(a,b,n):
 d=10**n;a*=d;b*=d
 return [str(F(a.numerator//a.denominator,d)),str(F(-(-b.numerator//b.denominator),d))]
Path('e07_quiet_k_haar_collar_gate.json').write_text(json.dumps(dict(edge=[[0,2,3,2],3],chord=str(rk),physical_e_p_r='full Haar',physical_w='same cap r=1e-7 and true repair',physical_k_effective_Haar_mass=bounds(qlo,qhi,25),corrected_average_over_k_uniform_in_w_common_raw=bounds(new_lo,new_hi,53),joint_true_Haar_cap_integral=bounds(lo,hi,73),common_raw_conditional_upper=bounds(norm_hi,norm_hi,40)[1],exact_pair='k->k^-1 at fixed all other e,p,r,w, actual Wilson factor unchanged; old Pf/cofactor not assumed even',sheets=rr),indent=2))
