# Rare-index-relative two-cavity influence and improved native pressure bound

Original AP overlap, fixed physical m=a/N and fixed q, same canonical positive collar and β=4logN. This is the fixed positive regulator history, not the microscopic massless law. Actual diagnostic real index tilt μ_h=e^(hI−F(h))μ at |h|≤cβ from 14:42; here I is complex native overlap index. Improves genuine F'' lower from √β to N prefactor at same broad local fugacity. Not an extensive variance or macroscopic clock conclusion.

## Deterministic average influence GIVEN a rare j update
Fix j cavity, actual admitted states U and U_j differing only j (we do not average or assume j typical), and choose i uniform random translated cavity sufficiently distant >C log N. For each legal i replacement x define exact two-cavity relative likelihood R_i=[ρ(U_ij)/ρ(U_j)]/[ρ(U_i)/ρ(U)]. All gauge factors and real h tilt cancel in R_i because supports separated and integer relative index additive (sign-polynomial locality as earlier). For each of finitely many literal positive regulator loads use two diagonal normalized scattering blocks E_(ij)=M_i^-1 C_i B_i G B_j and E_(ji)=C_j B_j G_j B_i (exact one-edit row identity). Exact block formula det(I+offdiag E)=det(I−E_(ij) E_(ji)); negligible determinant linearization error from exponential nonlinearity as previous. Thus
 min(1,|log |coordinate determinant ratio||) ≤ C min(1,||E_(ij)||_HS ||E_(ji)||_HS) + O(N^-A)
for arbitrarily prescribed A choosing larger separation constant; when product norms ≤1/2 use log trace bound on product, other case clipped. Signed fixed-q linear combination likewise, or directly sum clipped with fixed multipliers.

For fixed U,U_j, the j row uses actual fixed G_j, so uniform random i averaging yields
 avg_i ||E_(ji)||_HS² ≤ C/V ||B_j G_j||_HS² ≤ C N²/V,
using fixed-size HS anchor B_j. For the i row, even arbitrary i replacement has ||M_i^-1||≤CN by Woodbury and physical mass, so
 avg_i ||E_(ij)||_HS² ≤ C N²/V ||G B_j||_HS² ≤ C N⁴/V.
These inequalities hold even if replacement x sampled separately for each i by any distribution, since bounds are uniform in x. Cauchy product gives average clipped log R ≤C N³/V=C/N. Reverse from fixed base U_j with fixed j update back to U gives identical bound for reciprocal, including testing x from exact new i conditional. Conditional TV lemma 16:12 therefore yields **uniform in the fixed j transition** avg of TV(p_i before j, p_i after j) ≤C/N (plus vanishing geometric overlap exclusions). This is rare-relative because averaging i occurs AFTER fixing U,U_j, with no division by probability of a topology-changing j.

Sharper adaptive expression for future work: before worst massive floor it is bounded C(N/V) Σ_load ||B_j G_j||_HS ||G B_j||_HS (and reverse term), so need reduced local inverse Palm bound conditioned on actual index-changing j; unconditional CLR doesn't supply relative rarity. Products rather than sum of row squares essential.

## Native conditional-score variance
P_i exact single-cavity heatbath projection, s_i=(I−P_i)I, d_i=||s_i||². Translation covariance of μ_h (index and AP line unchanged by site sign rephase) makes d=common d_i. d≥p*=e^−C log²N by original two local charge cap lower on broad thermal exteriors uniformly h.

For a distant pair i,j freeze common outside BOTH cavities first. Conditional admissible support factors; choose any allowed fixed reference for its two inner values. Exact relative index additivity gives representation I=I_ref+J_i(U_i)+J_j(U_j) in this conditional pair, with each J_i range bounded O(K) by sign trace locality. Thus s_i=(I−P_i)J_i there, J_i unchanged under j-update. Projection identity and symmetric j heatbath yield
 <s_i,s_j>=−(1/2) E[(P_i J_i(U)−P_i J_i(U_j))(I(U)−I(U_j))]
with expectation integrating frozen exterior afterwards. The reference term cancels in differences and J_i bounded-testing variation controlled by corresponding actual conditional TV; no assumption J_i globally independent of remote exterior. Since integer index difference satisfies |Δ_j I|≤|Δ_j I|², condition on fixed j transition, average i above, then stationarity gives |E_(i,j)<s_i,s_j>|≤ C d/N (E|Δ_j I|²=2d). For close/overlapping independent translations use Cauchy bound d, and their fraction O(log⁴N/V) negligible relative 1/N. This avoids requiring globally disjoint catalog; each sampled position is uniform and each pair geometry estimated separately.

For L independent uniform translates (allow repeats with negligible close-pair estimate), S=Σ s_i. In product probability of catalog and actual U, exact <I,S>=L d and E S² ≤L d+C L² d/N. Cauchy gives
 Var_(μ_h)(I) ≥ L d/(1+C L/N).
Take L≈N (or greater, saturates same order), then F_N''(h)=Var_(μ_h)(I) ≥c N exp(−C log²N) uniformly |h|≤cβ. Spatial parity at zero and integration yield F_N(h) ≥c h² N exp(−C log²N). This beats the earlier √β prefactor without controlling full rare product normalization and uses NO independent assumption on native gauge fields. Still lower vanishes rapidly, no intensive susceptibility lower, no claim exact index-specific atom, no massless vacuum weight, no literal protected macroscopic clocks or additional scoring credit.

The averaging scale (N^3/V) uses four-dimensional (V=N^4) and uniformly bounded cavity anchors. In the logarithmic expansion, small product is sufficient even when one individual off-diagonal row is large: after the block determinant reduction the trace is expanded in the product, not the separate rows. At overlap or near separation the full score covariance is bounded by (d), before any conditional likelihood expansion.
