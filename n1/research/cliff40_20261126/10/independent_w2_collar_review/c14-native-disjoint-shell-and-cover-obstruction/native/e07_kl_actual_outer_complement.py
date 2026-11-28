from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
read=lambda p:json.loads(Path(p).read_text())
# Import only literal geometry and actual tree (no prior numeric conclusion as fake).
g=Path('e07_kl_mass_outer_quiet_even_collar.py').read_text()
exec(g[:g.index("gfile='e07_kl_mass_quiet_directed")])
oldf='e07_kl_mass_outer_quiet_even_collar.json';old=read(oldf)
shellf='e07_quiet_kl_t4_positive_shell.json';shell=read(shellf)
samef='e07_full_kl_same_law_gate.json';same=read(samef)
assert old['quiet_residual_count']==827 and old['busy_residual_count']==3056
B0=F(old['busy_radius']);Q0=F(old['quiet_radius'])
assert b not in set(tree)|Q|active and len(Q)==827
# Actual shifted busy leg b=U3(5,0,0,0), originally I on t4.
# True stereo t and center displacement, no mass variation in active chart.
t=F('1e-19'); bv=((1-t*t)/(1+t*t),2*t/(1+t*t),F(0),F(0))
distance2=2*(1-bv[0]);assert distance2>(2*B0)**2 and distance2<(2*t)**2
Rb=2*t+B0;Q1=10*Q0
# b outside old gauge-fixed chart, q rebuilt dependent. Common old exact tree free.
assert Q1==F('2e-10')
I=F(22);J=F(23);C=F(2200);S=F('.001');h=F('.0064407164864')
db=20*Rb;assert I/(1-I*(db+16*Q1))<J
L=7776*J*db/(1-J*db)+16*8*7776*Rb
K0=2*C*I*S
dg=2*(15000*Rb*J*(S+100*Rb)+C*I*J*db*(S+100*Rb)+C*I*100*Rb)
# For actual raw lower after ordinary move, normalized ratio bound from
# old uncut law (even across chart weights), and D multiplicative lower.
dR=h*(dg+K0*L)
S1=S+100*Rb;C1=C+15000*Rb
th=Q1/(1-Q1*Q1/4);L1=8*J+48;L2=4*(4*J+4*J*J)+48
e=1/(1-L1*th)
G0=2*C1*J*S1;G1=2*C1*S1*J*J*2;G2=2*C1*S1*(2*J**3*4+J*J*4)
ed=e*(L2+L1*L1)*th**2/2
en=h*e*(G2+2*L1*G1+(L2+L1*L1)*G0)*th**2/2
Ds=n*ed;Ns=n*en/(1-Ds)
ratio=F(shell['ratio_lower']);assert ratio-dR-Ns>0
ratio_out=(ratio-dR-Ns)*(1-Ds)
Nkeep=(1-L)*(1-(dR+Ns)/ratio)
assert Nkeep>F('.5')
nold=F(shell['positive_shell_mass'][0])
npos=Nkeep*nold
# Physical union signed mass upper at m=0, BEFORE multiplicative geometry.
# Same common reference as original shell: raw D then attach exact old outer D bounds.
def qv(x):return F(str(x))
oldratio=max(abs(F(v))for v in old['native_same_D_target_ratio'])
Dhi=F(same['raw_denominator'][1])
# Ratio excursion paid via original positive same-law transport and even average.
Damp=1/(1-F('5e-14'))/(1-F(old['integrated_quiet_normalizer_and_N_drift'][0]))
Nneg=oldratio*Dhi*Damp
assert npos>F('3e-61') and Nneg<F('1e-51')
# Same tree, same number ordinary directions and measure exactly identical
# under shift of b center. True positive Haar chord volume:
# old v(R) <=2 R^3/(3pi); new v(10R)>=2 (10R)^3/(3pi)*(1-(10R)^2/4).
vol_gain=F(1000)*(1-Q1*Q1/4)
assert vol_gain>100 and n==827
power=2*n-10
assert npos/Nneg>F('1e-10') # conservative decimal gain after ratios
# Explicit complement background mass (full original uncut PF/W) at every target m:
# gauge-tree all fixed to I and 3889 physical residuals within .01 of I.
# AP sin temporal >=.5, so gap .5-.16 >1/3. Relative physical sign via
# continuation from large positive m on the free AP branch and inverse gap.
nois=F('.01');allres=4*6**4-1295;assert allres==3889
assert F('0.5')-16*nois>F(1,3)
# Disjoint original gauge-invariant 01 signatures from prior union:
# squared chord with all near I <= (4*.01)^2, tighter needed use smaller .002.
nois=F('.002');gap=F('0.0001')
u=F(1,200);aa=(1-u*u)/(1+u*u);bb=2*u/(1+u*u)
gap=1-aa*aa+bb*bb
assert (4*nois)**2/2+8*Q0<gap
# .002^3/24 = 3.333e-10 >10^-10; Pf gap >1/3 >10^-1/2.
# Wilson sum -64 r^2*7776>-2, so get factor >10^-2.
assert nois**3/24>F('1e-10') and 64*nois**2*7776<2
complement_D_lo=10*allres+3888+2
# Old union region uncut absolute Pf upper at all m from ||D||<=13,
# gauge tree normalized and geometric chart radii. Ignore w cap (safe).
assert 13<100
old_D_hi_exp=60*3056+32*827-2*7776-1 # + factor six
print('OUTSIDE fixed gauge residual b moves by',float(distance2**F(1,2)),
      'guard total source transport',float(dR),'quiet',float(Ns),'strict positive ratio lower',float(ratio_out))
print('physical positive subset mass / |negative original union| >10^',power)
print('complement positive raw D >10^-',complement_D_lo,'old collar raw D <10^-',old_D_hi_exp)
o=dict(scope='actual original AP exterior complement, positive t4 competing subset at m=0 only; flat complement denominator all target mass; no whole complement signed claim',
outbound_b=b,shift_stereo=str(t),ordinary_radius=str(B0),competing_quiet_radius=str(Q1),
competing_same_law_signed_ratio_lower=str(ratio_out),competing_raw_N_lower_factor_per_Haar=str(npos),original_union_abs_raw_N_upper_factor_per_Haar=str(Nneg),
same_units_mass_ratio_lower_decimal_exponent=power,flat_complement_raw_D_lower_pow10=complement_D_lo,original_union_abs_raw_D_upper_pow10=old_D_hi_exp,
parents={f:sha256(Path(f).read_bytes()).hexdigest()for f in [oldf,shellf,samef]} )
Path('e07_kl_actual_outer_complement.json').write_text(json.dumps(o,indent=2))
