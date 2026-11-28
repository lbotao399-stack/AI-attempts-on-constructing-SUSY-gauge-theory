from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
obs='e07_kl_wide_x_pair_density.json'; r=json.loads(Path(obs).read_text())
src='e07_kl_two_source_link_holdout.py'; J={}
exec(Path(src).read_text().split("base='e07_kl_b_extended")[0],J)
x,q=J['xx'],J['q'];p=((0,1,0,0),2);a=((3,1,0,0),2)
assert all(sum(z in v for z in (x,q,p,a))<=1 for *_,v in J['G']['pla'])
rows=r['rows']; assert len(rows)==36
assert max(F(str(abs(x)))for x in (r['res'],r['rt']))<F('1e-11')
m=F(1,41472); d=F('1.06'); delta=F('.0073')
assert 2*F('.0018')*2<delta
# True Z=K_+^-1 from authentic small residual, projected Gram infinity
# row sums provide cert op rather than trusting computed singular values.
z0=F('1.23'); zi=F('1.24'); kd=F('2e-10')
assert all(F(str(x[3]))<F('1.507') and F(str(x[4]))<F('1e-13') for x in rows)
assert (F('1.507')+F('1e-9'))/(1-z0*kd-F('1e-10'))**2<z0*z0
assert z0/(1-4*d*m*z0)<zi
# Ratio T=Delta D H K_+^-1. Conditioning audits authentic primal/
# tangent H bounds; same free numerator factor cancels EXACTLY.
eh=F('1e-10');eht=F('1e-9');ed=F('2e-11')
ez=zi**2*kd+F('1e-10')
et=ed*2*zi+delta*eh*zi+delta*2*ez+F('1e-11')
du=2*delta*zi
assert et<F('1e-10') and du<F('.02')
# Half rank8 trace log; rank-truncation through order 10 exact remainder.
e_log=4*et/(1-du-et)+4*du**11/(11*(1-du))+F('1e-12')
assert e_log<F('5e-10')
# Derivative uncertainty conservatively <1e-6 (native K/H tangent).
zt=zi**2*d*4
ezt=2*zi*ez*d*4+zi**2*(d*eht+4*ed+F('1e-10'))+F('1e-10')
eTm=ed*(4*zi+2*zt)+delta*(eht*zi+4*ez+2*ezt+eh*zt)+F('1e-10')
tmp=delta*(4*zi+2*zt)
e1=4*(eTm/(1-du-et)+tmp*et/((1-du-et)*(1-du)))+F('1e-10')
assert e1<F('1e-6')
ztt=2*zi**3*(4*d)**2+zi**2*16*d
T2=delta*(16*zi+8*zt+2*ztt)
L2=4*(T2/(1-du)+(tmp/(1-du))**2)
interval=[]
for v in rows:
 c,g=map(lambda x:F(str(x)),v[1:3])
 radius=e_log+m*(abs(g)+e1)+L2*m*m/2
 interval.append((c-radius,c+radius))
lo=min(a for a,b in interval);hi=max(b for a,b in interval)
assert hi<-F('1.82e-9')
assert interval[0]!=interval[-1]
low=max(a for a,b in interval);high=min(b for a,b in interval)
assert high<low # at least two of the literal 36 true density ratios disjoint
# Pf difference interval (not ratio of guesses); positive weighted exact
# degree4 quadrature, P_+(node) between .9 and 1.1 uniformly all target m.
s0=json.loads(Path('e07_kl_wide_x_actual_signed_chart.json').read_text())
for row in s0['rows'][-1]['vals']:
 assert F('.92')<F(str(row[1]))<F('1.07')
assert (1-16*zi*4*d*m)*F('.92')>F('.9') # generous downward reserve
assert F('1.07')/(1-16*zi*4*d*m)<F('1.1')
Dlo=F('.9');Dhi=F('1.1')
actual_lo=Dhi*lo/(1+lo);actual_hi=Dlo*hi/(1-hi)
assert actual_hi<0
print('original D_- vs D_+ ratio per true x cubature node log interval',*[float(x)for x in (lo,hi)],'unscaled relative Pf D contrast divided by common free/geometry',*[float(x)for x in (actual_lo,actual_hi)])
print('nonconstant ratio witness gap among two physical nodes',float(low-high))
H=dict(log_ratio_lo=lo,log_ratio_hi=hi,delta_D_lo=actual_lo,delta_D_hi=actual_hi,node_nonconstant_gap=low-high)
sources=[obs,src,'e07_kl_wide_x_actual_chart_gate.py','e07_kl_wide_x_actual_signed_chart.json']
Path('e07_kl_wide_x_pair_density_gate.json').write_text(json.dumps(dict(scope='distinct actual AP original weight on both full x anchors, no net source sign; same full target mass',
 directed={k:str(v)for k,v in H.items()},parents={p:sha256(Path(p).read_bytes()).hexdigest()for p in sources}),indent=2))
