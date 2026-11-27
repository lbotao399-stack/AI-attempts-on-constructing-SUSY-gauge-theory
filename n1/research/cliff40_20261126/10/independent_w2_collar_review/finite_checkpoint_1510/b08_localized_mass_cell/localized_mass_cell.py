from fractions import Fraction as F
import json
V=1296; C=1412; eta=F(1,41472); rho=F(68,10**7); green=F(141200561,467026560); T=32
# Scalar periodic heat diagonal at T, min nonconstant eigenvalue 1/2, e>2.
hT=F(1,V)+F(V-1,V*2**16)
R=(green+F(T,V)+hT/rho)/(1-eta*T)
R0=F(117); M=F(5860000)
assert R<R0 and M*M>C*C*R0/rho
L=M*(1/rho+3*V*R0)
# Original same-law outward Haar p_bad <10^-14309. Global cap |P|<1e5059,
# |P O|<1e5062, positive normalization >1e-9224; signed loss<1e-494.
bad=(F(1,10**23)+M*F(1,10**26))/(1-F(1,10**494))
slope=4*M*L
tail=8*M*bad+4*bad*bad
step=F(48,10**27)
assert slope*step+tail<F(4,10**6)
print(json.dumps(dict(rho=str(rho),R_upper=str(R),M_upper=str(M),
 normalized_channel_good_Lipschitz_upper=str(L),
 determinant_Lipschitz_upper_rounded=float(slope),
 all_low_W_tail_effect_D_rounded=float(tail),
 illustrative_verified_center_floor='4e-6',sufficient_cell_radius=str(step),
 scope='requires verified same-law center; no archival anchor promotion'),indent=2))
