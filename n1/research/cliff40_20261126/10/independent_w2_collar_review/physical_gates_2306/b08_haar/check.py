from fractions import Fraction as F
from pathlib import Path
import hashlib,json
p=Path(__file__).with_name('native.json')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='b79ddf2ae3c8856022dc57ca0b196e7d8cf0a658b23ad68c02694b8f72604fa2'
native=json.loads(p.read_bytes())
n=36; V=n**4; ns=n**3; sites4=4*V
d=F(1,2**80); m0=F(1,12*V)
assert F(1,648)-m0>F(1,650)
assert F(1,650)-16*d>F(1,700)
r=700;r0=650
dg=16*d*r*r0
dg2=(r+r0)*dg
def mark_drift(g,dg):
 return 4*ns*(1152*d*g+144*dg)
eps=mark_drift(r,dg)
d_eps=mark_drift(r*r,dg2)
# For fixed beta, local-normalized mark differentiation adds only a logweight covariance.
logw_drift=6*V*dg
d_ave_eps=d_eps+4*eps*logw_drift
e_F=4*7*eps+2*eps*eps
d_F=4*(7*d_ave_eps+2000*eps+eps*d_ave_eps)
assert e_F<F(1,10**8) and d_F<F(1,1000)
for row,sgn in zip(native['endpoints'],[1,0,-1]):
 B=F(row['conditional_B_exact'])
 D=F(row['conditional_D_exact'])
 assert sgn*B>F(5,10**7) if sgn else B==0
 assert D+e_F<-8
fmargin=F(49,10**8)
assert F(5,10**7)-e_F>fmargin
# Derivative bound for P0=H(a)(1-a^4), H=128/25*a^20(1+a^24)/(1+a^36)^2.
lo,hi=F(999,1000),F(1001,1000)
assert 1-36*m0>lo and 1/(1-36*m0)<hi
hlo=F(128,25)*lo*(1+lo)/(1+hi)**2
hhi=F(128,25)*hi*(1+hi)/(1+lo)**2
hd=F(128,25)*hi*(44*(1+hi)/(1+lo)**2 +72*hi*(1+hi)/(1+lo)**3)
assert hd<1000 and 4*hlo*lo-hd*F(1,10**6)>8
assert 4*m0/(1-4*m0)<F(1,10**6)
assert 16*F(4,5)**2*(4-F(4,5)**2)*F(49,100)**2-e_F>8
# |s_i|,|tau_i|<2 throughout, both on patch and after patch averaging.
y1_hi=hi/(1+lo);y0_hi=(hi-lo)/(2*(1+lo))
tau_hi=4*F(4,5)**2*y1_hi
s_hi=tau_hi+2*4*max(F(2,1000),2*y0_hi)
assert y1_hi-F(49,100)<F(1,50) and s_hi+eps<F(13,10)
# sqrt(4 + p/2)-2 lower certified without rounding.
compl=F(9,10**8)
assert F(26,5)*compl+2*compl**2<fmargin
print(json.dumps(dict(fixture_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
 delta=str(d),delta_approx=float(d),pointwise_mark_drift=str(eps),pointwise_mark_drift_approx=float(eps),
 D_and_P_quadratic_drift_approx=float(e_F),pointwise_mark_derivative_drift_approx=float(d_eps),
 local_normalized_derivative_of_P_drift_approx=float(d_F),logweight_derivative_drift_approx=float(logw_drift),
 certified_joint_local_D_upper='-8',certified_sign_endpoint_margin=str(fmargin),
 complement_abs_mark_mass_ratio_strict_lower=str(compl),
 Haar_mass_lower='2^(-%d)'%(245*sites4),Sg_delta_bound=str(24*V*d),Pf_floor='700^(-%d)'%(6*V),
 scope='same fixed original beta and full probes; local restricted product-Haar patch or fixed field in it, no global signed claim'),indent=2))
