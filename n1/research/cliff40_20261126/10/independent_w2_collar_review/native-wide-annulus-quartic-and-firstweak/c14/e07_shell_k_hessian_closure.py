from fractions import Fraction as F
from pathlib import Path
from itertools import product
import json
# Exact native chord/Haar evaluator, validated Taylor moments from true shell.
prep=Path('e07_true_shell_signed_cancellation.py').read_text()
exec(prep[:prep.index('def sq(')])
# s=sin²theta = chord²*(1-chord²/4), not theta² approximation.
M2,M4,M6,M8=[mass(a,b,k)for k in (2,4,6,8)]
s1=((M2[0]-M4[1]/4)/m['k'][1],(M2[1]-M4[0]/4)/m['k'][0])
s2=(M4[1]-M6[0]/2+M8[1]/16)/m['k'][0]
assert s1[0]>0 and s2>0
old=json.loads(Path('e07_quiet_kl_joint_collar.json').read_text())
base=json.loads(Path('e07_full_e_r_p_all_6_gate.json').read_text())
B0,B1=map(F,base['physical_sums']['all']['unscaled_common_pf_raw'])
sig=[];err_transport=F(0);err_q4=F(0);err_l=F(0);Dtot=F(0); ss=[]
for i in range(6):
 p=json.loads(Path(f'e07_quiet_kl_native_ports_{i}.json').read_text())
 a=json.loads(Path(f'e07_full_e_r_p_{i}.json').read_text())
 hh=json.loads(Path(f'e07_quiet_k_hessian_{i}.json').read_text())
 if i==0:assert abs(F(a['Q'])-F(hh['Q']))<F('1e-18')
 assert hh['count']==356400 and abs(F(a['Q'])-F(hh['Q']))<F('1e-18') and abs(F(a['P'])-F(hh['P']))<F('1e-12')
 assert hh['Ymax']<7 and hh['maxP']<1.1 and hh['maxQ']<1e-5 and hh['max_k_c1']<1e-7
 z={k:F(str(v))for k,v in p['projection_caps'].items()}; rb={k:F(str(v))for k,v in p['right_B'].items()}
 assert z['AA']<F('.071') and rb['A']<F('.00014')
 # Compare geometry before/after actual w and l release. Purely physical Schur
 # connection, not a minimum observed projected cancellation.
 C={x+y:z[x+y]+z[x+'A']*2/K*z['A'+y]for x,y in product('kl',repeat=2)}
 B={x:rb[x]+z[x+'A']*2/K*rb['A']for x in 'kl'}
 t_l=aw['l']; dT_l=2*t_l/(1-2*C['ll']*t_l); dT_w=2*rW/K**2
 dc=z['kA']*z['Ak']*dT_w+C['kl']*C['lk']*dT_l
 bmax=B['k']+C['kl']*dT_l*B['l']
 db=z['kA']*rb['A']*dT_w+C['kl']*B['l']*dT_l
 cmax=C['kk']+C['kl']*dT_l*C['lk']
 assert cmax<F('.018') and dc<F('3e-7')
 pW=48*rW+4*F('.071')/K*2*rW/(1-F('.071')/K*2*rW)
 pL=8*C['ll']*t_l/(1-2*C['ll']*t_l)
 pshift=pW+pL; pf=1/(1-pshift)
 tr,F4=F(0),F(0)
 for row,lv,kv in zip(a['rows'],p['left_nodal']['l'],p['left_nodal']['k']):
  w,_,P,L,g=[F(str(v))for v in row]
  P+=F('5e-8');L+=F('2e-9'); g+=F('2e-12')
  # Direct local source ports before old active A injection, each nodal Y.
  K0=F(str(kv))+F('2e-9')+L*2/K*z['Ak'];L0=F(str(lv))+F('2e-9')+L*2/K*z['Al']
  am=K0+L0*dT_l*C['lk']; gm=g+L*2/K*rb['A']+L0*dT_l*B['l']
  da=L*z['Ak']*dT_w+L0*dT_l*C['lk']
  dg=L*rb['A']*dT_w+L0*dT_l*B['l']
  t1=8*cmax;t2=16*(cmax+cmax*cmax);dt1=8*dc;dt2=16*(1+2*cmax)*dc
  f1=2*am*bmax; f2=(4+8*cmax)*am*bmax
  nf=da*bmax+am*db
  df1=2*nf;df2=(4+8*cmax)*nf+8*dc*am*bmax
  Hcap=f2+2*t1*f1+(t2+t1*t1)*gm
  dH=df2+2*(dt1*f1+t1*df1)+(dt2+2*t1*dt1)*gm+(t2+t1*t1)*dg
  tr+=w*P*pf*(dH+Hcap*pshift)/2
  # Raw angular average degree exactly ≤2 in s=sin²θ. At s=1, local
  # rank8 K change norm≤2 and C small; obtain c2 from F(1)-F(0)-c1.
  Pstep=(1+2*cmax)**4; gstep=am*bmax*2/(1-2*cmax)
  F4+=w*P*pf*(gstep*Pstep+gm*(Pstep-1)+Hcap/2)
 tlo,thi=[F(a['raw_common'])*(1-F('2e-7')),F(a['raw_common'])/(1-F('2e-7'))]
 # c1 numerical proof: true projected base columns error <=5.6e-11;
 # after two exact Schur contractions => dc<2e-10 da<1e-9 db<2e-13;
 # original raw node g/p guards + derivative arithmetic. Pad below is
 # deliberately larger than that separate dimensioned propagation.
 c1=F(hh['quiet_k_c1']); ep=F('1e-11')
 # Explicit safe contraction/rank bounds for binary node precision.
 Amax,Bmax,Gmax=F('.02'),F('.000014'),F('.018')
 assert max(F(str(x)) for x in p['left_nodal']['k'])+F('2e-9')+F(str(hh['maxL']))*2*z['Ak']/K < Amax
 assert B['k']<Bmax and C['kk']<Gmax
 eps0=F('5.6e-11'); dvec=eps0*2/(K**2)
 dGA=eps0+2*F('.041')*eps0*2/K+F('.041')**2*dvec+F('5e-12')
 dAA=7*eps0+F('9e-13')+(7*eps0+F('9e-13'))*2*F('.031')/K+F('.13')*(dvec*F('.031')+2*eps0/K)+F('5e-12')
 dBB=eps0*F('.001')+F('3e-15')+F('.041')*2/K*(eps0*F('.001')+F('3e-15'))+F('.00014')*(eps0*2/K+F('.041')*dvec)+F('5e-15')
 assert dGA<F('2e-10') and dAA<F('1e-9') and dBB<F('2e-13') and hh['maxL']<.13
 dg0=F('2e-12'); p0e=F('5e-8'); g0m=F('1.01e-5')
 t1m=8*Gmax;t2m=16*(Gmax+Gmax**2)
 dt1m=8*dGA;dt2m=16*(1+2*Gmax)*dGA
 p1m=2*Amax*Bmax;p2m=(4+8*Gmax)*Amax*Bmax
 daRb=dAA*Bmax+Amax*dBB
 e1m=2*daRb;e2m=(4+8*Gmax)*daRb+8*dGA*Amax*Bmax
 M0=p2m+2*t1m*p1m+(t2m+t1m*t1m)*g0m
 M1=e2m+2*(dt1m*p1m+t1m*e1m)+(dt2m+2*t1m*dt1m)*g0m+(t2m+t1m*t1m)*dg0
 assert (F('1.101')*M1+p0e*M0)/2+F('1e-12')<ep
 sb=[x*y*v for x,y,v in product((c1-ep,c1+ep),(tlo,thi),s1)]; sig.append((min(sb),max(sb)))
 err_transport+=tr*s1[1]*thi*h[1];err_q4+=F4*s2*thi*h[1]
 err_l+=F(old['true_mixed_nodes'][i]['second_l_pad'])*thi*h[1]
 Dtot+=thi*(F(a['P'])+F('5e-8'))*pf*(1+2*cmax*aw['k'])**4
 ss.append(dict(i=i,c1=str(c1),transported_c1_pad=str(tr),quartic_full_coefficient_upper=str(F4),hessian_native_evaluations=hh['count']))
 print('physical k isotropic c1',i,float(c1),'var w/l bound',float(tr),'c2 physical bound',float(F4),'abs numeric c1 pad',float(ep))
cv=[a*b for a,b in product((sum(x[0]for x in sig),sum(x[1]for x in sig)),h)]
loss=err_transport+err_q4+err_l
Rlo,Rhi=B0+min(cv)-loss,B1+max(cv)+loss
assert Rhi<0
print('exact true shell sin² / sin⁴ moments',list(map(float,s1)),float(s2))
print('fresh signed k coefficient correction',float(min(cv)),float(max(cv)),'remainders [l, transported, k^4]',float(err_l),float(err_transport),float(err_q4))
print('all six true complete old .005-.020 annulus strictly',float(Rlo),float(Rhi),'original physical denominator ratio upper',float(Rhi/Dtot))
shell=[v*k*l*w for v,k,l,w in product((Rlo,Rhi),m['k'],m['l'],(wlo,whi))]
print('all six genuine original matched complete annulus signed integral',float(min(shell)),float(max(shell)))
def intv(a,b,k):
 z=10**k;a*=z;b*=z
 return [str(F(a.numerator//a.denominator,z)),str(F(-(-b.numerator//b.denominator),z))]
Path('e07_shell_k_hessian_closure.json').write_text(json.dumps(dict(raw_signed_all_six_at_fixed_w=intv(Rlo,Rhi,55),same_positive_uncut_ratio_upper=intv(Rhi/Dtot,Rhi/Dtot,42)[1],full_actual_repaired_joint_shell_mass=intv(min(shell),max(shell),80),physical_w_l_transport_abs=intv(err_transport,err_transport,56)[1],physical_quartic_k_abs=intv(err_q4,err_q4,56)[1],true_l_positive_even_abs=intv(err_l,err_l,56)[1],sheets=ss),indent=2))
