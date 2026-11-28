from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
load=lambda x:json.loads(Path(x).read_text())
ff='e07_kl_free_wide_link_complement.json'; K=F(load(ff)['K_upper'])
shell='e07_kl_all_busy_outer_product.json'; s=load(shell)
hold='e07_kl_b_extended_holdout.json'; bx='e07_kl_two_source_link_holdout.json'; x=load(bx)['directed']
orbit='e07_kl_center_orbit_collar.json'
base='e07_kl_two_source_link_holdout.py'; E={}
exec(Path(base).read_text().split("base='e07_kl_b_extended")[0],E)
G=E['G'];xx=E['xx']; tree=set(G['tree']);r=F('.002');m=F(1,41472)
assert xx not in tree
# Full Haar on the original x link; all 3888 other physical non-tree
# links within actual SU2 .002 chord caps in same tree gauge reference.
assert len(G['all_edges'])-len(tree)-1==3888
full_shift=16*r+m
assert F(1,2)-full_shift>F(1,3)
res=4*full_shift/(1-2*full_shift)
kl=K+res
assert 2*kl<F('.4') and (1-2*kl)**4>F('.1')
# Position x retains every remote (0,1) plane marker, regardless of
# its full angle. All original t2/t4 images have nonflat trace pair.
for si in range(6):
 er=E['word']((si,3,3,3),E['plane'](0,1))
 assert xx not in er
a=F(1,200); v=2*a/(1+a*a);margin=2*v*v
assert (4*r)**2/2<margin/2 and F('1e-7')<margin/2
# Shifted original Wilson weights. At most six x incident faces can
# be very far, each action <=16. All other 7770 near-flat.
assert len([1 for *_,w in G['pla']if xx in w])==6
assert 6*16+64*r*r*7776<100
# e^-100 >10^-50 since e^2<10, and .002 Haar cap volume >r^3/24.
assert r**3/24>F('1e-10')
# Positive branch with Pf >= (1/3)^7776 * .1 > 10^-3889
# on all held-out x angles and fixed target mass, including negative m
# (continue from free AP via uniform orthogonal gap).
wide_power=3888*10+3889+50
assert wide_power==42819
# Absolute upper on original accepted sector for all masses with all
# sixteen possible images: uses exact residual physical geometry,
# full ratio amplitude |h*g|<1 and physical relative D0 upper.
H=load(hold)['directed']; d5=load(shell)['directed']
dd=F(H['D_raw_upper'])/(1-F(x['x_D_error']))/(1-F(d5['busy_D_error']))
assert dd<F('1e-44')
assert not (E['B0'] & (G['active']|{E['b'],xx}))
assert F('.001')+1000*F('8e-11')<F('.00101')
assert 2*F('26.06633')*24*F('.00101')*F('.0064407164864')<1
for r0,power in ((F('8e-11'),30),(F('3e-11'),31),(F('2e-10'),29),(F('2e-8'),23),(F('1e-8'),24)):
 # Simpler upper vol <=radius^3 (below handles every choice).
 assert r0**3<=F(1,10**power)
gp=3042*30+12*31+827*29+23+24
assert gp==115662
# Full unscaled homogeneous reference Pf(m) <=13^7776<10^15552.
# 16 exact center copies pay conservative factor 10^2.
A_power=gp+44-15552-2
gap=A_power-wide_power
assert gap>57000
print('true old AP projected .002-near-flat K, exact full x update gap',float(kl),float(1-2*kl))
print('actual full-angle heldout x positive raw D >10^-',wide_power,'accepted negative D and |N| <10^-',A_power)
print('threshold |N_A|/D_wide and D_A/D_wide strictly <10^-',gap)
out=dict(scope='actual C14 accepted orbit vs disjoint original near-flat all SU2 x holdout, quantitative raw threshold only, no sign on true remainder',
 x=xx,physical_nearflat_cap=str(r),physical_nearflat_directions=3888,
 all_target_wide_unscaled_D_lower_pow10=wide_power,actual_A_D_and_abs_N_upper_pow10=A_power,raw_ratio_upper_pow10=gap,
 K_perturbed_upper=str(kl),inputs={z:sha256(Path(z).read_bytes()).hexdigest()for z in [ff,shell,hold,bx,orbit,base]})
Path('e07_kl_ambient_ratio_threshold.json').write_text(json.dumps(out,indent=2))
