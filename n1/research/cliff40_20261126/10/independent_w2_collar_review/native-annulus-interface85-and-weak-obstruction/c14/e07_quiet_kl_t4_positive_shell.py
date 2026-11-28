from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json
J=json.loads(Path('e07_full_e_r_p_all_6_gate.json').read_text())
Nlo,Nhi=map(F,J['physical_sums']['all']['unscaled_common_pf_raw']); wlo,whi=map(F,J['physical_sums']['w_Haar_cap_meas'])
K=1-2*F('.071'); hhi=F('.0064407164864'); rr=F('1e-7')
wl=48*rr; pww=4*F('.071')/K*2*rr/(1-F('.071')/K*2*rr); Ww=1/(1-wl-pww)
pilo,pihi=F('3.14159265358979323846264338327950288'),F('3.14159265358979323846264338327950289')
rk,rl,rinner=F('.02'),F('.002'),F('.005')
aa={'k':rk/(1-rk*rk/4),'l':rl/(1-rl*rl/4)}
tW=lambda d:2*d**3*(1-(d/(1-d*d/4))**2/6)**2*(1-24*d*d)/(3*pihi)
tWu=lambda d:2*(d/(1-d*d/4))**3/(3*pilo)
masslo=(tW(rk)-tWu(rinner))*tW(rl);masshi=(tWu(rk)-tW(rinner))*tWu(rl)
assert masshi>masslo>0
nodes=[]; old=F(0); delta=F(0);Dtot=F(0)
for i in (4,):
 p=json.loads(Path(f'e07_quiet_kl_native_ports_{i}.json').read_text()); c=json.loads(Path(f'e07_full_e_r_p_{i}.json').read_text())
 assert p['old_node_order']=='r_outer_p_inner' and len(c['rows'])==1296
 assert p['k']==[[0,2,3,2],3] and p['l']==[[0,4,3,4],3]
 z={k:F(str(v))for k,v in p['projection_caps'].items()}; ug={k:F(str(v))for k,v in p['right_B'].items()}
 assert z['AA']<F('.071') and ug['A']<F('.00014')
 assert max(z['kl'],z['lk'])<F('.0056')
 # Effective two-port kernel right after ALL old e,p,r,w, no k or l yet.
 C={x+y:z[x+y]+z[x+'A']*2/K*z['A'+y]for x,y in product('kl',repeat=2)}
 B={x:ug[x]+z[x+'A']*2/K*ug['A']for x in 'kl'}
 # Release l analytically first, then k for every true l in its cap.
 lt=aa['l']; kt=aa['k']; mul_l=1/(1-2*C['ll']*lt); epsl=2*lt*mul_l
 Ck=C['kk']+C['kl']*C['lk']*epsl; Bk=B['k']+C['kl']*B['l']*epsl
 vpt={'l':C['ll']*mul_l,'k':Ck/(1-2*Ck*kt)}
 nl=8*vpt['l']; nk=8*vpt['k']; pf_l=1/(1-nl*lt);pf_k=1/(1-nk*kt)
 assert C['kl']>F('.005') and C['lk']>F('.005') and max(Ck,C['ll'])<F('.018')
 dL,dK=F(0),F(0); count=0
 for row,lv,kv in zip(c['rows'],p['left_nodal']['l'],p['left_nodal']['k']):
  w,_,P,L,g=[F(str(v))for v in row]
  ll0=F(str(lv))+F('2e-9'); kk0=F(str(kv))+F('2e-9'); L+=F('2e-9');g+=F('2e-12')
  assert ll0<F('.00076') and kk0<F('.00076')
  Ar={x:q+L*2/K*z['A'+x]for x,q in [('k',kk0),('l',ll0)]}
  # For k derivative accounting after any actual l, propagate its two
  # actual (nonconstant) source arms including mixed cross measured above.
  Ak=Ar['k']+Ar['l']*epsl*C['lk']
  gbase=g+L*2/K*ug['A']
  gl1=2*Ar['l']*B['l']*mul_l**2
  g_at_l=gbase+lt*gl1
  def envelope(x,A0,B0,C0,g0,PF0):
   t=aa[x]; cx=vpt[x]; mul=1/(1-2*C0*t)
   g1=2*A0*B0*mul*mul
   g2=(4+8*cx)*A0*B0*mul*mul
   fx=8*cx;fy=16*(cx+cx*cx)
   return (P+F('5e-8'))*Ww*PF0*(g2+2*fx*g1+(fy+fx*fx)*(g0+t*g1))/(1-fx*t)*t*t/2
  dL+=w*envelope('l',Ar['l'],B['l'],C['ll'],gbase,F(1))
  dK+=w*envelope('k',Ak,Bk,Ck,g_at_l,pf_l)
  count+=1
 assert count==1296
 base=F(c['raw_common'])/(1-F('2e-7'))
 dx=J['sheets'][i]
 ry=list(map(F,dx['corrected_conditional_result_over_w']))
 dd=list(map(F,dx['correlated_r_e_true_uncut_D']))
 assert ry[0]>0 and dd[0]>0
 Nlo=ry[0]*dd[0]*F(c['raw_common'])*(1-F('2e-7'))
 Nhi=ry[1]*dd[1]*base
 old+=base*dL*hhi;delta+=base*dK*hhi
 Dtot+=base*(F(c['P'])+F('5e-8'))*Ww*pf_l*pf_k
 nodes.append(dict(case=i,Ckl=str(C['kl']),Clk=str(C['lk']),new_k_transport=str(Ck),second_l_pad=str(dL),second_k_pad_conditioned_on_real_l=str(dK)))
 print('true cross k/l after all p,r,e,w',i,'kl/lk',float(C['kl']),float(C['lk']),'after moving l k connector',float(Ck),'l,k even pads',float(dL),float(dK))
Clo,Chi=Nlo-old-delta,Nhi+old+delta
assert Clo>0
both=[Clo*wlo*masslo,Chi*whi*masshi]
cond=Clo/Dtot
neg=json.loads(Path("e07_quiet_kl_joint_collar.json").read_text())
minus=abs(F(neg['joint_physical_haar_integral'][0]))
assert both[0]>minus
print('true original positive t4 shell raw',float(Clo),float(Chi),'actual shell Haar Wilson mass',float(masslo),float(masshi))
print('matching physical original denominator gives ratio lower',float(cond),'joint actual positive signed mass',list(map(float,both)),'lo pos / previous worst negative',float(both[0]/minus))
def intv(a,b,j):
 p=10**j;a*=p;b*=p
 return [str(F(a.numerator//a.denominator,p)),str(F(-(-b.numerator//b.denominator),p))]
Path('e07_quiet_kl_t4_positive_shell.json').write_text(json.dumps(dict(k_outer=str(rk),k_inner=str(rinner),l_outer=str(rl),physical_t4=True,positive_raw_sum=intv(Clo,Chi,56),positive_shell_mass=intv(*both,80),wilson_geometric_shell_cap_mass=intv(masslo,masshi,45),ratio_lower=intv(cond,cond,45)[0],old_negative_magnitude_upper=str(minus),true_same_common_pf=True),indent=2))
