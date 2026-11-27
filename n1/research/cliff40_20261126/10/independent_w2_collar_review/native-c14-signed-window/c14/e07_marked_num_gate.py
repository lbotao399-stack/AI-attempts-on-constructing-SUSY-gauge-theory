from pathlib import Path
from fractions import Fraction as F
import json
m=json.loads(Path('e07_marked_num_ports.json').read_text()); g=json.loads(Path('e07_marked_den_port.json').read_text())
v0,vL,vR=[F(m[k])for k in ('v0','vL','vR')]; a=F(g['all_active_port_inverse_upper'])
assert a<F('.459') and v0<F('.000152') and vL<F('.333') and vR<F('.000270')
# Positive measure original q24 mean Pf by exact even quartic and paired physical B correction.
txt=Path('e07_outer_positive_q24_2.txt').read_text()
line=next(x for x in txt.splitlines()if x.startswith('COMPLETE original positive q24'))
assert ' 2 31104 ' in line and txt.count('genuine positive 24-cell q')==24
v,ctr,_=map(F,line.split('[')[1].split(']')[0].split())
mean=(v+F('4.1e-7'))*F('.97')/(1-F('1.50')*(ctr+F('2e-8')))**12
assert mean<F('.91454')
con=F('.044')/(1-2*F('.044')); rp=(1+2*con)**4*mean
assert rp<F('1.323')
Hnorm,Wnorm=F('.00366'),F('.0335')
# ||Fcut||_2^2 <= (2/pi) e^-8 /16, using pi>3.14 and e^8>2980.
assert (F(2)/F('3.14')/2980/16)<Hnorm**2
# ||W||_2^2 <= sqrt(2/pi) / 80^(3/2), proven from semi-circle density.
assert F(2)/F('3.14')/80**3<Wnorm**4
HW=Hnorm*Wnorm
rows=[]
for t in map(F,('1e-5','2e-5','3e-5','4e-5','1e-4')):
 b=1/(1-2*a*t); gt=a*b
 l1=40+16*gt; l2=40+32*(gt+gt*gt)
 g1=2*vL*vR*b*b;g2=(4+8*gt)*vL*vR*b*b
 ga=v0+t*g1
 h2=HW*rp*(g2+2*l1*g1+(l1*l1+l2)*ga)/(1-l1*t)
 drift=t*t*h2/2
 denup=F('.0023')*(1+t*t*(l1*l1+l2)/(2*(1-l1*t)))
 up=F('-5.75883575e-14')+drift
 print('t',float(t),'g1, g2',float(g1),float(g2),'signed full second derivative cap',float(h2),'drift',float(drift),'original signed N upper',float(up),'ratio upper if negative',float(up/denup)if up<0 else None)
 rows.append(dict(t=str(t),drift=str(drift),N_upper=str(up),ratio_upper_if_negative=(str(up/denup) if up<0 else None)))
Path('e07_marked_num_window.json').write_text(json.dumps(dict(pf_anchor_mean=str(mean),pf_anchor_spatial_integrated_sup=str(rp),signed_H_W_L1_upper=str(HW),windows=rows),indent=2))
