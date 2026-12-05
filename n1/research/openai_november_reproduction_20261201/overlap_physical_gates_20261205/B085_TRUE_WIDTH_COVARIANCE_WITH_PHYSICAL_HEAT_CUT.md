# B08.5: actual width-law covariance for the signed odd heat mark with the original spectral cut
December 5, 2026. Original admitted AP massless overlap fields and gauge law (#325), with actual β=4 log N and the unchanged literal Ward Fourier multipliers. This note complements B085_POSITIVE_WIDTH_KERNEL_CAPTURE.md. The output is an absolute comparison, not a relative sign or score change.

## Dominated width excess on every original field
Let W_g denote the original Wilson/collar gauge weight. Z_0=∫W_g p_D, Z_m=∫W_g p(D_m), R_m=Z_m/Z_0, D_m=m+(1−m)D. Let p̂_u be the actual same-history width Pfaffian p(D+αP)/(1+α)^(r/2), u=α/(1+α), with any deterministic physical Gaussian factor kept separately and restored; Ẑ_u=∫W_g p̂_u. For 0<u≤m≤1 one has fieldwise
  0≤p̂_u−p_D≤p(D_u)−p_D≤(u/m)²[p(D_m)−p_D].

For the first two inequalities, on invertible fields use the exact compressed Cayley formula for p̂_u. The full p(D_u) has the same formula with K instead of the P compression, and each sorted singular value of a compression is at most the corresponding uncompressed singular value by the min-max approximation number characterization. For singular fields the established rank-capture formula differs from p(D_u) by sqrt(det W)≤1 and compression to S of K_h; if capture fails then p̂_u=0. The massless original p_D is also zero there. This proves the same inequalities without any approximating gauge-field substitution.

For the final inequality, original D obeys exact Kramers symmetry inside each complex λ eigenspace and chirality pairs λ with its conjugate. Nontrivial singular values lie in quartets, so the Pf contribution for such a quartet with original singular value σ is σ²+z²(1−σ²). Eigenvalue 1 contributes one. A null space of dimension k contributes z^(k/2), an even power because A09 index is divisible by four and each chiral nullity is even, hence total k is divisible by four. Thus at fixed field p(D_z) is a polynomial in z² with nonnegative coefficients, and subtracting its constant proves the last inequality, conditional on the A09 nullity property just specified. On a sector where only even (not fourfold) nullity were known, the generally safe bound in this argument would instead be linear in (u/m). No claim is made that lifted Aα singular values necessarily remain balanced quartets.

There is an exact measure identity, not an approximation:
  μ̂_u=(1−θ)μ_0+θ μ_Δ, θ=(Ẑ_u−Z_0)/Ẑ_u ≤(u/m)²(R_m−1).
Here μ_Δ is the actual normalized nonnegative excess law W_g(p̂_u−p_D), if its mass is nonzero. Both supports are retained, including newly captured singular fields.

## Exact native signed heat block
For each native AP momentum p and each actual E or B source pair, let O(p) be one of the literal real signed chirality-odd pairings of K on the fine gauge field, optionally with the exact original heat/soft filter added symmetrically to the two legs. Assume a real even squared filter bounded by one; insert its square root into each leg. The original p_D law is used, with the original chirality projection and charge conversion. In the prior ambient estimate the normalized Fourier clover maps satisfy ||J_A(p)||²_HS≤C ℰ/V at every p and field, where V=N⁴ and ℰ is the original Wilson plaquette deficit; the prior true auxiliary-mass pressure yields E_m(ℰ/V)≤C/β, with the same β and original collar.

Fix 0<a<1/2; write O_a for O with the original symmetric additional spectral cut |D|≥a. Define O_{u,a} by applying the exact transported odd width response to the same two cut literal legs:
  K_u^odd = K − u² K P K_P(1+u² K_P²)⁻¹ P K
using original K on invertible fields, and its high-space version with P_S on captured singular fields. The doubled literal leg cut vanishes on the exact zero slots. On captured singular fields the exact LDU from the earlier note shows these cut legs couple precisely to the high A_h response, so contact restoration uses the corresponding I−u P_S factor on that space. No altered propagation clock, color marks, AP phase or centered time coefficients are introduced. O_{u,a} is only a spectrally cut comparison under the true positive-width law; uncut raw source marks on zero-body d=2 strata are not represented by this positive normalized law.

Three direct bounds control the change in this cut comparison:

1. Original low end omitted. For any original σ<a, two genuine singular-pair factors give p_D ||K 1_{0<|D|<a}||≤[a/(m²(1−a²))]p(D_m); this is the ratio σ sqrt(1−σ²)/(σ²+m²(1−σ²))≤a/[m²(1−a²)]. Therefore |E_0(O−O_a)|≤C a R_m/[m² β(1−a²)]. Exact-zero original two-source terms vanish by A09, and no divided inverse is needed there.
2. Real normalized covariance of the unchanged cut mark. Since |O_a|≤Cℰ/(Va), the density increment and the normalization subtraction give |E_(μ̂_u) O_a−E_0 O_a|≤C [(u/m)²R_m+θ]/(β a).
3. Two-leg width error in the TRUE width law. The odd resolvent identity gives |O_{u,a}−O_a|≤C uℰ/(Va²) at fixed field. Against p_D do not use a⁻²: Pf double saturation already gives the stronger integral bound C uR_m/(m²β). Against the actual increment W_g(p̂_u−p_D) use the pointwise a⁻² bound and the same pressure comparison to get C(u/a²)(u/m)²R_m/β. These sum in the exact positive-law decomposition, with no unknown normalization denominator, since Ẑ_u≥Z_0.

Taking a=u<1/2 proves
  |E_(μ̂_u) O_{u,u}(p) − E_0 O(p)| ≤ C u R_m/(m² β)
uniformly at the actual AP momentum p. Finite sums of E/B pairs and the original clock multipliers sin(pt), sin(p)cos(pt), each bounded by one, have the same bound after the original 1/N Fourier average. If the existing local remainder from the soft-filter decomposition is appended, include its separately established exponential absolute error. This covers the true width normalization covariance and two-leg response simultaneously for this cut comparator. It does not imply the uncut physical width reader is close or that the actual native signed denominator exceeds the displayed error. The auxiliary mass ratio R_m must still be controlled on a scale useful for the physical width u; no uniform bound on R_m for such m has been assumed. No score credit.
