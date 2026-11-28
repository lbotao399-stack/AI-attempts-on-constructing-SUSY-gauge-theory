from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
read=lambda p:json.loads(Path(p).read_text())
chart='e07_kl_wide_x_actual_chart_gate.json'
opened='e07_kl_wide_x_two_open_haar.json'
density='e07_kl_wide_x_pair_density_gate.json'
C=read(chart);O=read(opened);P=read(density)['directed']
d=O['directed'];rw=F(O['w_radius']);r=F(O['radius'])
shift=F(d['w_shift']);eN=F(d['outer_raw_N_drift']);eD=F(d['outer_D_relative'])
drho=F(d['open_true_D_minus_over_plus_upper'])
# Uniform over every actual w cap value: original same x rule and
# exact wide-angle normalizer for t3+; t3- differs by <1.36e-8.
# Density enclosure for both fixed original chart normals.
assert F(P['log_ratio_lo'])>-F('1.4e-8') and F(P['log_ratio_hi'])<0
D0lo=F('.8999999'); D0hi=F('1.1000001')
origNlo=min(min(abs(F(z[k]))for k in ('N_lo','N_hi'))for z in C['certs'])
origNhi=max(max(abs(F(z[k]))for k in ('N_lo','N_hi'))for z in C['certs'])
# Four unmarked conditional ratio intervals derived from true raw
# joins, not assumed equal. Same wider interior conditional errors
# hold also in narrowed single spectator due monotonically smaller
# Haar second moment; calibrate w independently, H never differentiated.
alo=(origNlo/D0hi-shift-eN)*(1-eD)
ahi=(origNhi/D0lo+shift+eN)/(1-eD)
assert 0<alo<ahi
# First exact bound for full equal-volume comparison over common mark.
# Actual W/Pf conditional D(H) ratio pointwise for each retained w.
lw=4*18*2*rw/(1-18*2*rw)+48*rw
drlo=(1+F(P['log_ratio_lo']))*(1-lw)**2*(1-eD)**2
assert 0<drlo<drho<1
unc=(alo*drlo-ahi,ahi*drho-alo)
assert unc[0]<0<unc[1]
# Deterministic witness m=0 showing needed estimator precision for
# raw unmarked full-x contrast, not claimed directed net sign.
dat='e07_kl_wide_x_actual_signed_chart.json';s=read(dat)
v=s['rows'][2:]
assert len(v)==2 and all(z['labels'][1][0][0]==3 for z in v)
val=sum(F(str(z['N']))for z in v)
assert abs(val)<F('2e-17')
witness_half_gap=abs(val)/2
strict='e07_kl_all_busy_outer_product.py';z={}
exec(Path(strict).read_text().split("base='e07_kl_two_source_link_holdout.json'")[0],z)
# Select one genuine spectator outside marks, x-plaquettes, D4 and B0.
q=z['q'];b=z['b'];c=z['c'];x=z['zx'];e=((5,0,0,1),0)
hits=set().union(*(set(v)for *_,v in z['P']if x in v))
loop=set().union(*(z['W']((3,3,3,3),((j,1),)*6)for j in range(4)))
pool=z['Q']-hits-loop-{q,b,c,e,x}
j=sorted(pool)[0]
assert j not in set(z['tree'])|set(z['Creads'])|set(z['Bread'])|set(z['Tre'])
# Only on positive chart, shrink this actual cap radius to .8, no
# other geometry changed or det-weight independence assumption.
rad=r*F(4,5)
vfrac=(rad/r)**3/(1-r*r/4)
alpha=drho*vfrac
assert alpha<F('.513')
def sign_rule(c):return c*ahi-alo
assert sign_rule(alpha)<0
# Same common H(w)>4900 and original uncut positive denominator.
p= -4899*(alo-ahi*alpha)/(1+alpha)
assert p < -F('2e-6')
assert vfrac>F('.512')
ret=(rad/r)**3*(1-rad*rad/4)*(1-eD)**2
assert ret>F('.51199')
assert 2*(shift+eN)>10**8*witness_half_gap
vals=dict(full_unmarked_mm_lo=unc[0],full_unmarked_mm_hi=unc[1],true_ratio_mag_lo=alo,true_ratio_mag_hi=ahi,
 true_D_minus_over_plus_open_lo=drlo,true_D_minus_over_plus_open_hi=drho,
 selected_positive_radius=rad,selected_positive_retention_lower=ret,actual_selected_H_weighted_D_ratio_upper=alpha,
 sign_definite_normalized_raw_union_upper=p,m0_numeric_unsigned_target=witness_half_gap,
 certified_full_exterior_pair_enclosure_width=unc[1]-unc[0])
print('uncut physical both sign abs ratios before H, full exact common H-weighted signed ambiguity',*[float(k)for k in (alo,ahi,*unc)])
print('fixed m0 N_−+N_+ numerical signal (not directed), needed half-resolution',float(val),float(witness_half_gap))
print('physical trim x-spectator',j,'actual H-weighted positive/negative D ratio upper',float(alpha),'ratio for genuine sign-supported union ',float(p))
files=[chart,opened,density,strict,dat]
Path('e07_kl_wide_x_sign_definite_union.json').write_text(json.dumps(dict(scope='full equal-volume W-prime pair raw net unknown; one actual sign-definite shifted union with positive chart physical spectator cap trimmed',
 actual_quiet_spectator=j,directed={k:str(v)for k,v in vals.items()},inputs={k:sha256(Path(k).read_bytes()).hexdigest()for k in files}),indent=2))
