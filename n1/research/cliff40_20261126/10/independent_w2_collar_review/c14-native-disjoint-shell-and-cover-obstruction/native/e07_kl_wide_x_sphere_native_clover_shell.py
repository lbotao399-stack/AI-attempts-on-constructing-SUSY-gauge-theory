from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json,sys
from decimal import Decimal, localcontext
sha={}
def read(name):
 p=Path(name); raw=p.read_bytes();sha[name]=sha256(raw).hexdigest();return raw.decode()
def ld(name):return json.loads(read(name))
oldgate=ld('e07_kl_wide_x_sphere_mass_target_cubic_gate.json')
assert F(oldgate['mass_radius'])==F(1,41472)
N=ld('e07_kl_wide_x_bulk_source_classes.json')
nq=N['classes']['quiet']; nc=N['classes']['bulk_clover']
assert (nq,nc)==(835,2989)
oldq,oldc=F('2.4e-9'),F('4e-10')
newq,newc=F('2.49e-9'),F('7.94e-10')
assert 16*newq<F('4e-8') and newc<newq
# Same full-angle J/P cut, generous actual C/S bounds separately from near-node tight ones.
source=read('e07_kl_wide_x_sphere_mass_target_open_pad.py')
original={}; old=sys.argv;sys.argv=['','--wide-quiet']
exec(source,original)
changed={};exec(source.replace("F('2.4e-9')","F('2.49e-9')").replace("cap=F('4e-10')","cap=F('7.94e-10')").replace("rough<F('3e-17')","rough<F('4e-17')"),changed);sys.argv=old
assert original['rough']==F(oldgate['opened_pad'])
# Last 61 exceptional coordinates (p and r both already open) exactly as before.
# Preexisting last61 calculus applies uniformly on the enlarged source bounds, checked below.
native={};exec(read('e07_kl_wide_x_last63_native.py').split('# New chord radii')[0],native)
X=native['X'];W=native['W'];tags=native['tags']
L=[v for k in X if k not in ('quiet','bulk_clover','frozen_p_r_centers') for v in X[k]]
assert len(L)==61
assert F(50)+changed['dC']+sum(native['rt'](sum(h*h for h in native['H'].get(v,{}).values()))*F('4e-13') for v in L)<51
assert F('.002')+sum(native['rt'](sum(b.get(v,0)**2 for b in native['B']))*F('4e-13') for v in L)<F('.0021')
last=sum(native['terms'](v)[-1]for v in L)
lW=sum(8*sum(len(tags(v)&pla)for pla in W)for v in L)
d=F('4e-13')
lastpad=last/(1-2*lW*d)*F(3,10)*d*d/(1-d*d/4)
assert lastpad<F('6.23e-19')
newpad=changed['rough']-F('6.23e-19')+lastpad
frozen=F(oldgate['complete_frozen_lower'])
newraw=frozen-newpad
assert newraw>F('5e-19')
# Positive actual uncut Pf/W comparison relative to identical p/r/x/w and
# other fixed-to-center spectators. Full angular 3 bound covers homotopy.
# Each independent new nonp link occurs in exactly six physical Wilson faces;
# no marked w plaquette incidence. Small shift dD <=16 max chord.
G=F(3); dD=16*newq
logPf=7776*G*dD/(1-G*dD)
logW=48*(nq*newq+nc*newc)
ell=logPf+logW
assert 2*ell<F('.003')
# cap chord a has radial density proportional to s^2 sqrt(1-s^2/4) ds.
geo=((newq/oldq)**3*(1-newq**2/4))**nq*((newc/oldc)**3*(1-newc**2/4))**nc
assert geo>10**2400
weighted_gain=(1-2*ell)*geo
assert weighted_gain-1>10**2710
# Old-domain signed upper from same F interval and opening pad; no use of old ratio.
oldupper=F(oldgate['normalized_lagrange_intervals'][0][1])+sum(F(c)for c in oldgate['physical_radius_poly_charges'])+F(oldgate['complex_fourth_remainder'])+original['rough']
assert oldupper<F('6e-17')
shellraw=newraw-oldupper/geo
assert shellraw>F('5e-19')
# Wider positive ORIGINAL denominator chart A, not a sign certificate on A.
# Expand same 3824 nonp chords all the way to .001, preserving other supports.
aa=F('.001')
ee=7776*G*16*aa/(1-G*16*aa)+48*(nq+nc)*aa
assert ee+ell<600
# exp(-x)>3^-ceil(x), used only as conservative exact lower.
# For numerical cost guard, compare exact geometry after denominator scaling
# in each class and cap lower Haar bounds, without enormous subsecond q powers.
geom_q=(aa/newq)**3*(1-aa**2/4);geom_c=(aa/newc)**3*(1-aa**2/4)
assert geom_q>F(6)*10**16 and geom_c>F(19)*10**17
assert (F(6)*10**16)**nq*(F(19)*10**17)**nc>F(3)**600*10**68000
# Upper bound original repaired N/D of nested positive shell, not using ratios
# with mixed mass: true full x Pf relative to same-mass free from compact rank8.
tm=F(1,41472)
Lx0=F('.297')+tm*F('.115')/(1-2*tm)
ln= sum(12*d/(1-3*d) for d in [F('.004002'),F('.004002'),F('1.001e-6')])+logPf
assert (1-2*Lx0)**4*(1-ln-logW)>F('.02')
# w away from its singular center; near-source summation gives sin(theta) H<.006,
# and real lower sin(theta_w)>.499e-6, W_mark>.99 on existing true tube.
assert F('.006')/(F('4.99e-7')*F('.99'))<13000
newupper=F(oldgate['normalized_lagrange_intervals'][0][1])+sum(F(c)for c in oldgate['physical_radius_poly_charges'])+F(oldgate['complex_fourth_remainder'])+newpad
shellupper=(newupper+oldupper/geo)/((1-1/geo)*F('.02'))*13000
assert shellupper<F('5e-11')
print('wider same-law D / shell D > 1e68000; shell contribution divided by wider D < 5e-68011')
print('new opening pads/last', [float(z) for z in (changed['qpad'],changed['bpad'],lastpad,newpad)])
print('strict shell raw and repaired ratio',float(shellraw),float(shellraw*4900/9),'native log density',float(ell))
with localcontext() as ctx:
 ctx.prec=22
 def lg(a):return (Decimal(a.numerator)/Decimal(a.denominator)).log10()
 print('log10 gain shell / old actual same-law D>',lg(weighted_gain-1))
v=dict(scope='original native beta8 N6 full mass and actual p/r/x/w, nested disjoint nonp physical clover/quiet shell; no ambient sign or ambient mass',oldq=str(oldq),oldc=str(oldc),newq=str(newq),newc=str(newc),quiet_n=nq,clover_n=nc,log_density_guard=float(ell),signed_shell_relative_raw_lower=float(shellraw),same_law_shell_repaired_ratio_lower=float(shellraw*4900/9),D_shell_over_old_lower_power10=2710,wider_same_coordinate_chord=str(aa),D_wider_over_shell_lower_power10=68000,shell_N_over_Dwider_upper='5e-68011',new_opening_pad=float(newpad),input_sha=sha)
Path('e07_kl_wide_x_sphere_native_clover_shell.json').write_text(json.dumps(v,indent=2)+'\n')
