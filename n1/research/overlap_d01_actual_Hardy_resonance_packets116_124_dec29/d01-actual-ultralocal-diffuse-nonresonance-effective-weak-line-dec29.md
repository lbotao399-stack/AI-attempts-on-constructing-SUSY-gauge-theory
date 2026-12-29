# Actual local chiral coupling + nonresonance gives weighted weak-line geometry in a rank-two diffuse/ultralocal band

Concrete geometric supplier to packet122, on a named actual two-state class. This uses actual bare D locality (uniform row/column Schur of original half-overlap under stated Wilson collar/kernel assumptions), not source moments alone. It shows which specific **resonance** remains when diffuse and ultralocal directions coexist. No occurrence estimate or grade; does not infer that all actual bad geometries are of this form.

## 1. Actual geometry and true chiral inverse

At fixed actual period, broad true positive low band E (all c<t0≤q, q/t0≤P) has exactly two quaternion lines each chirality, no true kernel on this class. Each combined pair span admits orthonormal quaternion frames (g_σ,p_σ), with g genuinely diffuse site cap ||g_σ(x)||≤P a² (ordinary finite color/spin) and p supported up to counting tail ≤P a² on at most P microscopic sites (or absorb fixed poly count); assume p H≤P/a (automatic lattice). For actual Hardy unit row its overlap with p core ≤P a (because local ψ(a)~a²×log), tail ≤P a² counting; overlap g≤1. Thus scaled bare lifts g_σ^*, a p_σ^* have H≤P and exact low overlaps in this orthonormal frame, while actual unprojected physical normalized coordinates in this scaling (divide p by a) have cap polynomial. No native alignment: these two directions are diffuse/ultralocal geometry, not assumed eigendirections. This supplies T=diag(1,a) effective low scaling in122, without needing diagonal John ellipsoid.

Let K=P_- D P_+ restricted to E, true paired chiral positive block of original massless half-overlap. GW/D†=ΓDΓ normal algebra implies on true height c, mixed singular d_c=c sqrt(1−c²) and centered inverse mixed singular sqrt(c^-2−1)=d_c/c²; singular frames matched up to fixed conjugation/charge phase, as original. On low c≤q≪1, d_c~c and normalized inverse s(c)=q sqrt(c^-2−1)~q/d_c. Use these true native singular frames for physical projectors.

Write K in diffuse/poor frames:
   K = [[k_g, eta_1],[eta_2,k_p]], quaternion scalars (or paired reality's 2x2 complex scalar convention).
Actual D locality row/column absolute Schur ≤P (uniform on specified collar) gives
   |eta_1|+|eta_2| ≤ P a² .
Indeed for localized p core, ||K† g||_∞≤P a² by actual row sum and g cap; inner product ≤P a² sqrt(#core) (poly), outside tail ≤P a² by D bounded norm. Opposite reflection same. This is direct actual locality in bare lattice units, not low covariance inverse. If core physical volume v instead fixed poly sites, bound P sqrt(v)+tail; this note uses ultralocal v≤P a⁴.

Assume diagonal magnitudes d_g=|k_g|,d_p=|k_p| nonzero in ACTUAL local block with
   d_g,d_p ≥ q a^{o(1)},   d_g,d_p ≤P q,
   |d_g−d_p| ≥ max(d_g,d_p)/P .                         (NR)
Here a^{o(1)} means lower can shrink subpower in a, uniformly, so inverse scales s_g=q/d_g, s_p=q/d_p satisfy 1/P≤s_g,s_p≤a^-o(1). The final relative-gap condition is actual NONRESONANCE of compressed diffuse and localized energies; not assumed true everywhere. Both may be inverse-poly or much smaller than q in actual height, no c-gap to higher broad lines required beyond t0. Native heights near diagonal d's by Weyl.

## 2. True spectral mixing bound and effective inverse

Write ε=P a² offdiag norm. Hermitian dilation of K has diagonal block eigenvalues ±d_g,±d_p; spectral separation |d_g−d_p| and d_g+d_p, ε≪both by NR. Resolvent/projection via finite matrix eigen-equation (or Davis-Kahan) bounds offdiagonal mixing of paired left/right singular frames by
   theta ≤ P ε/max(d_g,d_p) ≤ P a min(s_g,s_p).
Factors β absorbed since q=a/β. Precisely each native good/poor paired line within O(theta) of its named subspace, exact phase on diagonal, top block norm defect O(theta²). This follows from eigen-equation in dilation and fixed relative separation plus Weyl; no use of height-squared gap which would give weaker units. Original c↔d monotone on low, true native height projectors same lines. Actual true s values comparable to s_g,s_p, constants→1 in subpower scaling.

Normalized low mixed inverse qX in (g,p) frames has diagonal magnitude ~s_g, ~s_p respectively, offdiagonal ≤P theta(s_g+s_p), and relative diagonal correction O(theta² s_other) small versus corresponding s because s values a^-o(1). Apply scaled T_±=diag(1,a) to form effective mixed matrix A0=T_+ qX T_-^T. It has good diagonal magnitude ~s_g, poor diagonal ~a² s_p, offdiagonal ≤P a theta (s_g+s_p) ≤ P a² s_g s_p. Exact determinant magnitude product (paired norm convention) scales by a², so its two quaternion effective singulars satisfy
   lambda_good ~ s_g,       lambda_poor ~ a² s_p .
Effective SVD rotates each scaled good/poor frame by angle omega≤P a² s_p: apply same dilation estimate since scaled dominant s_g≫a² s_p and offdiag ≤P a² s_g s_p. Quaternion phases do not affect norms. All constants polynomial and subpower factors indicated, no actual spectral vacancy assumption. If s_g≥R_N polynomial big threshold, good BIG; otherwise active SMALL at worst.

## 3. Weighted spectral projection criterion of122

Before effective SVD rotation, true native projector on a scaled frame T=diag(1,a) has diagonal entries≤1 in norm, forward good→poor offdiag ≤theta/a≤P min(s_g,s_p), reverse poor→good ≤a theta. After effective unitary mixing omega, good column remains polynomial: new diagonal bounded 1+P omega(1+theta/a)=1+a^{2-o(1)}P, reverse offdiag ≤P(a theta+omega+omega² theta/a)=a^{2-o(1)}P. Poor column amplification
    D_poor ≤ P (1+min(s_g,s_p))
and good D_good≤P on both signs for each distinct true height. Thus actual SMALL poor effective unmarked product
    lambda_poor D_{+,poor} D_{-,poor} ≤ P a² s_p (1+min(s_g,s_p))²
is rapidly tiny (all s subpower in a). This is genuine WEAK class 122 despite potentially superpoly unweighted oblique poor projections.

For good effective output, transfer marked input from good itself polynomial (r_good=min(1,lambda_good) bounded below inverse-poly since d_g≤Pq). For marked input on poor, use EXACT native intertwining in effective SVD (packet120):
    |P^+_{poor,good}| lambda_good
       =lambda_poor |P^-_{good,poor}| .
Hence |P^+_{poor,good}|/r_poor ≤D_{-,poor}/lambda_good≤P (1+min(s_g,s_p))/s_g≤P, since lambda_good~s_g, same reflection. If good SMALL active, extra lambda_good factor in122 condition bounded by R_N polynomial (and D_good poly). For good BIG condition same directly. Thus ALL weighted criteria of122 actually follow on this nonresonant two-state physical geometry. Result full fixed displayed-degree sharp comparison on this class, arbitrary independent true height masks and actual ordinary sublists, no c-gap, even if unweighted spectral obliqueness huge. Exact same original weighted marked sources and fixed physical delay as122.

## 4. Remaining specific resonant geometry

Equal-mixing two-state countermodel 121 cannot have relative nonresonance NR under these actual local offdiag bounds if true d heights distinct at comparable c and split ≳max d/P. However actual locale can allow VERY close but distinct true heights (diagonal compressed d_g,d_p nearly equal within a²), hence strong mixing even at intermediate c~q/s with s=a^-o(1). Arbitrary sharp masks separate such tiny splittings, so locality alone does not exclude residual. Need genuine source-weighted rarity of compressed diffuse/localized near-resonance or a stronger actual structural theorem (not inferred from Gaussian/raw bond tails). Likewise general broad rank, multi-scale non-ultralocal support and true kernel cases not covered. This is a concrete actual geometric supplier on restricted named two-state case, not all-history probability/score. Peer requested for singular-frame and weighted projection estimates.
