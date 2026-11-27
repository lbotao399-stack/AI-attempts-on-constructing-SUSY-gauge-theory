from pathlib import Path
from fractions import Fraction as F
import json
exec(Path('e07_marked_outer_haar.py').read_text().split('receipt=dict')[0])
Tmax=F('5e-6'); Tmin=F('1e-6'); rqrad=F('1e-18'); Rq=F('5e-15')
G0=F('2.73'); Gbase=G0+G0*G0*2/(1-2*F('.044')); Gs=Gbase/(1-2*Tmax*Gbase)
dD=16*Rq+24*rqrad; Gw=Gs/(1-Gs*dD)
assert Gw<21
slope=7776*Gs*dD/(1-Gs*dD)+1392*rqrad
s0=F('.001'); Y=F('101.6'); ds=48*rqrad; dY=(2*3530+2*F('50.8'))*rqrad
dg=dY*Gw*(s0+ds)+Y*Gs*Gw*dD*(s0+ds)+Y*Gs*ds
pic=[]
for i,suf in [(1,'_t1'),(2,'')]:
 pp=json.loads(Path('e07_marked_num_ports'+suf+'.json').read_text())
 gd=json.loads(Path('e07_marked_den_port'+suf+'.json').read_text())
 a0=F(gd['all_active_port_inverse_upper']);v0,vL,vR=[F(pp[k])for k in ('v0','vL','vR')]
 b=1/(1-2*a0*Tmax); at=a0*b
 l1=40+16*at; l2=40+32*(at+at*at)
 g1=2*vL*vR*b*b; g2=(4+8*at)*vL*vR*b*b
 gt=v0+g1*Tmax
 # Actual native positive-q24 mean and projected Pf rank8 supremum argument.
 z=Path(f'e07_outer_positive_q24_{i}.txt').read_text()
 line=next(s for s in z.splitlines()if s.startswith('COMPLETE original positive q24'))
 assert f' {i} 31104 ' in line and z.count('genuine positive 24-cell q')==24
 vv,ctr,_=map(F,line.split('[')[1].split(']')[0].split())
 mean=(vv+F('4.1e-7'))*F('.97')/(1-F('1.50')*(ctr+F('2e-8')))**12
 assert mean<F('.91454')
 pq=(1+2*F('.044')/(1-2*F('.044')))**4*mean
 h=F('.00366')*F('.0335')*pq/(1-l1*Tmax)
 # θ even native proof for both frozen roots, true uncut support and same nonflat replay family.
 even=Tmax*Tmax*h*(g2+2*l1*g1+(l1*l1+l2)*gt)/2
 off=h*(dg+gt*slope)/(1-slope)
 dn=Tmax*Tmax*(l1*l1+l2)/(2*(1-l1*Tmax))
 Dbase = [('.00222646760998','.00223354392057'),('.00222648275125','.00223352941883')][i-1]
 Dlo,Dup=map(F,Dbase)
 Dlo*= (1-dn)*(1-slope); Dup/=(1-dn)*(1-slope)
 # Pinned actual narrow normalization from original true paired native anchors.
 N0=[('9.89558817e-15','5.32654671e-14'),('-1.04405860e-13','-5.75883575e-14')][i-1]
 nl,nu=map(F,N0)
 pic.append((nl-even-off,nu+even+off,Dlo,Dup))
 print('t'+str(i),'theta genuine paired cofactor drift and full exterior collar drift',float(even),float(off),'raw N bounds',float(pic[-1][0]),float(pic[-1][1]),'true D bounds',float(Dlo),float(Dup))
N1,N2=pic
assert N1[0]>0>N2[1]
# Inactive W* exactly matches at centers. Each marked direction central
# excursion attenuates W* by <=20θ² (reflection-even), plus actual 5 marked
# transverse e plaquettes and native remaining exterior chord.
log_Wpair=2*(20*Tmax**2+40*rqrad+8*7722*4*Rq)
# Fixed native base physical Pf ratio, actual t5 point rank24 log +1.851621e-6 +/-2e-7.
raw_pf_log=F('2.051621e-6')
adj=1/(1-raw_pf_log-log_Wpair)
j=N1[1]*adj+N2[1]
assert j<0
# Denominator of negative sum is actual t2 conditional real positive D.
A1=N1[0]/N1[3]; A2=N2[1]/N2[3]; AU=j/N2[3]
assert AU<-F('1e-13')
# Positive uncut weight over equal transported quotient Haar volumes, same geometry.
d_ratio_lo=(1-raw_pf_log-log_Wpair)*N1[2]/N2[3]
d_ratio_hi=adj*N1[3]/N2[2]
assert d_ratio_lo>F('.996') and d_ratio_hi<F('1.004')
print('uniform conditional signs of distinct rooted Haar collar pieces',float(A1),float(A2))
print('same-law t1/t2 physical AP mass ratio lies',float(d_ratio_lo),float(d_ratio_hi),'matched joint integrated signed ratio relative t2 probability <=',float(AU))
# True AP probability same order lower: h48^8 D>.1e-23, same exact free Pf
# floor for t1 and t2, identical inactive anchor log loss <=.700572.
tube=(Tmax-Tmin)*(2*rqrad/3)**2/20
assert tube>F('1e-44')
assert rqrad**3/24>F('1e-56') and Rq**3/24>F('1e-45')
vol_exp=44+56*(len(Br)-1)+45*len(Qr)
p_floor=vol_exp+930+1+24
assert A1>F('1e-12') and -AU>F('1e-13')
print('strict positive t1 complement component within original uncut AP >10^-'+str(p_floor+12),'and true matched union negative magnitude >10^-'+str(p_floor+13))
Path('e07_marked_pair_positive_complement.json').write_text(json.dumps(dict(theta_window=[str(Tmin),str(Tmax)],true_original_positive_conditional_lower=str(A1),negative_conditional_upper=str(A2),original_pointwise_D_mass_ratio=[str(d_ratio_lo),str(d_ratio_hi)],matched_signed_upper_relative_to_t2_AP_probability=str(AU),per_collar_probability_floor_exponent=p_floor),indent=2))
