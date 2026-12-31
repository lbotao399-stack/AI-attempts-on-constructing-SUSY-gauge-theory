# Genuine old self-height masked covariance: finite matrix positive variance reduction

Following the exact raw-row decomposition from the rank-free Fourier survivor note §6, the remaining balanced old-span term can be reduced to a single positive normalized old spectral variance, with no height count. This is actual physical algebra on the same original old roster, not a new source bound.

Fix complete supported actual old row matrix T, finite row dimension r (r=2k complex physically paired conventions), A=T K_m T† invertible on supported full rank, G=Re A=m T K_m†K_m T†>0. Rank-deficient actual exterior read F_I=0 can be omitted. Actual compressed K_I=K_m−K_m T† A^-1 T K_m, exact Re K_I=m K_I†K_I=m K_I K_I† and TK_I=K_I T†=0. For each true native height c define
A_c=T E_c K_m E_c T†, P_c=G^-1/2 Re(A_c) G^-1/2, p_c=Tr P_c,
B_c=G^-1/2 A_c G^-1/2, B=G^-1/2 A G^-1/2.
All P_c≥0 and Σ_all c P_c=I_r, Σ p_c=r. B=I+iJ with J Hermitian, hence ||B^-1||≤1. Let U be actual near-mass c≤C_*m, m=aρ. Native half-GW resolvent on E_c in U has antiHermitian-to-real norm ratio bounded by C(C_*), including c=0. Thus its skew piece is bounded in Hermitian form by constant times Re K_m on each E_c. Congruence yields ||B_c||₁≤C p_c for c∈U (split real PSD and skew Hermitian form; ||skew||₁≤C Tr P_c).

Exact normalized old self cells are
M_cd=G^-1/2 T E_c K_I E_d T† G^-1/2=δ_cd B_c−B_c B^-1 B_d.
This retains independent actual native masks, no replacement A^-1 by inverse of a truncated low matrix. In particular define positive normalized old height-dephasing energy
D_c=Tr Re M_cc=m ||K_I E_c T† G^-1/2||HS²,
D_U=Σ_{c∈U} D_c≥0.
Since TK_I=0 only the COHERENT sum over E_c annihilates; D_U measures failure after separate masks.

## 1. Dimension-free in number of actual heights

For c∈U, D_c=p_c−Re Tr(B_c B^-1 B_c), so |second|≤C² p_c² by trace norm and ||B^-1||≤1. If p_c≤κ0=1/(2C²) (fixed threshold), D_c≥p_c/2. For small-p_c heights S, Σ_{c∈S}p_c≤2D_U. Every offdiagonal M_cd has nuclear norm ≤C² p_c p_d, and M_cc ≤C p_c+C²p_c². Thus all low cells incident to a small height contribute ≤C_r D_U, using Σ_{d∈U}p_d≤r. No individual height lower bound.

For large heights L, cardinality ≤r/κ0 fixed. Exact accretivity and normality of K_I give
||G^-1/2 T E_c K_I||HS²=D_c/m.
On native near-mass d, m|K_m|² ≥c(C_*)/m on E_d, so
||E_d T† G^-1/2||HS²≤C m p_d.
By Schatten product Cauchy,
||M_cd||₁≤C sqrt(D_c p_d)
for any c,d∈U. Summing only large heights uses fixed cardinality and Σ p_d≤r, giving ≤C_r sqrt(D_U). Thus exact two-sided comparison:
D_U ≤ Σ_{c,d∈U} ||M_cd||₁ ≤ C_r (D_U+sqrt(D_U)).
The lower bound is trace real of diagonal cells and their nuclear norms. D_U is itself bounded O(r) by diagonal triangle, so upper ≤C_r sqrt(D_U). None of these constants depend on number or spacing of native heights or old Gram conditioning.

## 2. Actual external old-span coefficients

In the exact raw-row reduction, h_f=b_f T P_U, b_f=f K_m T† A^-1 (same coefficient for every actual c), right endpoint analog. Define normalized coefficient β_f=b_f G^1/2. Then
||K_m T† A^-1 G^1/2||op²
=(1/m)||G^1/2 A^-† G A^-1 G^1/2||op
=(1/m)||B^-†B^-1||op≤1/m,
hence ||β_f||≤||f||/sqrt(m)≤P_N ρ^-1/2 for literal physical external norm ≤P_N sqrt(a). Consequently
Σ_{c,d∈U} weight |h_f E_c K_I E_d h_g†|
=Σ weight |β_f M_cd β_g†|
≤P_N ρ^{p−1}(D_U+sqrt(D_U))
for physical max-height fractional p. This pointwise bound avoids old coefficient inverse conditioning and the native height count. Same original F_I integration. It would be enough to prove E_m F_I sqrt(D_U)=o(ρ^{1−p}) (or corresponding event decomposition), but that is a new actual spectral source requirement, not furnished by the present algebra.

D_U involves the diagonal sum of separate sharp-native-height responses of the normalized old row bank. Existing coherent positive pair derivative gives TK_I=0 exactly, not D_U=0; smooth spectral polynomial or uniform mass derivative sees continuously weighted sums, and cannot resolve arbitrarily near-tied distinct native heights (previous accepted near-tied obstruction). The actual balanced saturated branch with localized constrained range can have finite D_U through localized/diffuse hybridization. No claim of physical suppression or score; this is an exact positive reduced target for the remaining old self-height matrix.
