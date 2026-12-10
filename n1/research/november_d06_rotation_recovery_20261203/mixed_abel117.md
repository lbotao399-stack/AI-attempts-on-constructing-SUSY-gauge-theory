# R117 supporting lemma — interval Abel weights for alternating half-electric operators

D06 Issue #300 / PR #303, human Renko6626, original Wilson–Majorana only, native Dot research lane, input `43d94fd18262b44bb010bc505b5ba36d02b9b74c`. No Codex. This is an actual original midpoint local thermal-norm supplier for combined-degree **mixed half-electric finite approximants**, not a hard-spectrum theorem for a multi-cut stress. The transfer normalization and spin weights are the original `all_slab_majorana_transfer.md` e43f6139774cd87ca54f764fa8f9705667c8726c (11),(13),(14) and R116 `hessian_candidate116.md` 08adb4dee4839c4e14df91edc954df05e4445e87 §3. The all-spin exponential Bessel ratio, joint character-price and original nonbacktracking bounds are those of independently reviewed R117 `sandwich117.md` §§1–3.

## 1. A weighted interval Abel inequality

At a fixed finite spatial torus, K is the product of central positive electric convolutions on the stored links, acting identically on Fock; one-link spin projections Π_j for j=0,1/2,... have scalar electric eigenvalues k_j>0 decreasing to 0. For a finite union of touched links use the simultaneous spin label j (the other factors commute/cancel in the relevant product). Let B be a bounded gauge/Fock matrix multiplier (or any bounded operator with the stated bandedness) of operator norm ≤L_B and linkwise spin bandwidth d_e≥0, rounded to integer when needed. Work on the *full* simultaneous Peter–Weyl/Fock core, before imposing the physical Gauss subspace. Intermediate charged factors are never replaced by separately projected ones.

For each touched link e choose two nonnegative sequences u_e(j) increasing and v_e(j) decreasing to zero. Write u_e(j)=Σ_(l≤j) Δu_e(l), including Δu_e(0)=u_e(0), and v_e(j)=Σ_(m≥j) Δv_e(m), with Δv_e(m)=v_e(m)−v_e(m+1/2). Product expansion by Tonelli gives the weight ∏u_e(j_e)v_e(j_e) as a nonnegative sum of rectangular interval projections [l,m]. At any such rectangle, bandedness implies
```
 P_[l,m] B = P_[l,m] B P_[max(0,l−d),m+d].
```
The statement holds also for an empty rectangle, whose contribution on the left is zero. Hence its squared output norm is ≤L_B² times the squared enlarged input projection norm. Summing the increments and reconstructing the input weights gives the general bound
```
 Σ_j (∏_e u_e(j_e) v_e(j_e)) ||Π_j B ζ||²
   ≤ L_B² Σ_j [∏_e u_e(j_e+d_e) v_e(max(0,j_e−d_e))] ||Π_j ζ||² .    (A)
```
The reconstruction may include formerly empty output intervals l>m whose expanded intervals are nonempty; including them only increases the right side. No product of neighboring spin-block-count factors appears. For purely increasing weights use the corresponding upper-tail rectangular version, with the input weight u(j+d). For purely decreasing weights use the lower-tail version with input v(max(0,j−d)). The proof is the R116 Abel argument with **both** endpoint bounds instead of only one, now needed because a mixed placement gives a nonmonotone product weight.

## 2. Combined degree for any fixed sequence of half-electric conjugations

Write B_+=K^(1/2) B K^(-1/2), B_-=K^(-1/2) B K^(1/2), initially on the finite PW core. For a nonnegative bandwidth vector D define the increasing spin weight
```
 R_D(j)=∏_e exp((4 j_e D_e+2D_e²+3D_e)/β).
```
On this exact original electric link, R117's all-spin Riccati comparison gives both ratio bounds
```
 k_j/k_(j+d), k_(max(0,j−d))/k_j ≤ exp((4jd+2d²+3d)/β)
```
for integer d≥0. Half-integer fixed representation shifts may be rounded upwards. This is a bound for every spin; no fixed-n approximation. In particular each ± conjugation of a bounded raw B of degree d satisfies (|B_\pm ψ|²≤L_B²\sum_j R_d(j)|Π_jψ|²) by R116.

Suppose an outer prefix P (a product of already estimated conjugations) obeys
(|P ζ|²≤L_P²\sum_j R_D(j)|Π_j ζ|²)
on the finite PW core. Append B_+ on its right. The weighted norm under this bound becomes the output weight (R_D(j)\prod_e k_{j_e}) of (B K^{-1/2}ψ). Apply (A) with u=R_D and v=k coordinatewise. After canceling the input K inverse factors the weight is
```
 R_D(j+d) ∏_e k_(max(0,j_e−d_e))/k_(j_e) ≤ R_(D+d)(j).
```
The last inequality is exact in exponent: (4(j+d)D+2D²+3D+4jd+2d²+3d=4j(D+d)+2(D+d)²+3(D+d)).

If instead append B_-, the weighted output is (R_D(j)/\prod_e k_{j_e}) on (B K^{1/2}ψ), a purely increasing product. The upper-tail Abel inequality gives the input weight (R_D(j+d)\prod_e k_{j_e}/k_{j_e+d_e}), which satisfies exactly the same combined-degree bound. Starting from P=identity proves for any fixed finite sequence of signs σ_i and bounded raw multipliers B_i with norms L_i and degrees d_i:
```
 ||(B_1)_(σ1) ... (B_m)_(σm) ψ||²
   ≤ (∏ L_i²) Σ_j R_(Σ d_i)(j) ||Π_j ψ||².                  (B)
```
In particular the mixed A_- B_+ and A_+ B_- both have the same degree-sum price, not a repeated per-factor thermal Cauchy–Schwarz loss. Untouched link factors commute and cancel; arbitrary joint matrix-valued dependence on touched links or their finite Fock fibers is allowed. One may reverse the sequence or take adjoints, with the same raw degrees and norms. At each fixed cutoff the finite-bandwidth operators and their adjoints preserve the finite PW core, and for actual smooth thermal eigenvectors use the elementary fixed-shift polynomial spin ratios of R113/R116 (degree is finite at each cutoff) to justify the fixed-domain composition. The stronger exponential ratio (B) supplies uniform pricing, not a new domain for an untruncated analytic rational multiplier.

## 3. Actual original thermal norm and precise limits of this supplier

R116 §3 has the single-cut joint spin character MGF under the actual original midpoint X=K^(1/2) C K^(1/2) physical trace (positive eigenbasis, original signed-TV cost). Apply (B) on physical input eigenvectors, using full-space norms of intermediate charged operators. No charged-state thermal trace or multiple-time independent spin moment is needed. Then the R117 character comparison in sandwich117 §2, with the **combined** degree d=Σd_i, yields the same thermal norm bound
```
 ||P||_(ν_X,2) ≤ (∏ L_i) O(1) exp[O(β^(-1/4)) Σ_e d_e + 2.2 Σ_e d_e²/β]
```
whenever max_e d_e/β≤.28, on its original log calendar β=4log N and strict subpole with the actual joint-spin MGF. Fixed-order raw derivative words are allowed if moved to the far right by the finite derivative product rule: D commutes K, differentiating a fixed-order path product preserves its representation bandwidth and costs only a polynomial in length; the rightmost derivative norm on each spin tuple is a fixed polynomial in its bounded roster of spins. Absorb this into polyβ times extra exp(j_e/β) on only fixedly many links (bounded additive offsets to d), as in sandwich117 §2. This is a thermal L² estimate of an actual composed approximate operator, not a claim about the positivity/thermal density associated with that composition.

For a product of any fixed number of anchored rational path factors of the exact class in sandwich117 §4, expand their individual raw B^-1 path series before applying the mixed conjugations. Each path word is bounded degree in every raw link with its actual visit multiplicities, norm bounded by its scalar s^l times fixed endpoint CAR factors. If all anchors lie in one fixed bounded neighborhood and the **total** NB length across all factors is ≤L=floor(1.1β), then Σd_e≤l+C0, max d_e≤l/4+C0 as before. The degree-sum bound (B) allows exactly the original sandwich117 character/weighted-revisit budget and hence exponential thermal L² shell bounds in the total length with uniform polyβ constants. This also gives locality of the *approximant*: each term acts on its raw path-and-endpoint union even after the electric conjugations, because K factorizes over links and acts identically on Fock; terms form exponentially weighted balls about the common bounded anchor. The same row bound for its **midpoint** commutator with another such approximant at distant anchor follows from disjoint even raw support and thermal form Cauchy–Schwarz, with both adjoint norms also paid. Separate truncation of each factor at L would permit total length mL and does **not** satisfy the derived .28 maximal-degree condition in general. The combined total truncation is essential here.

This is only a supporting supplier for the next actual multicut analysis. It does NOT yet give the source-relative T-site weighted spectrum or a hard fsum of an alternating product, nor pay the untruncated composed residual involving electric inverse on an analytic rational multiplier. A two-cut transfer may introduce full K rather than half-powers in its eigenbasis relation, and its literal same-clock/overlapping source products still require exact audit. No physical hard/soft rotation or D06 conclusion inferred from the local thermal norm, no G or score change.

Finite exact and Lean checks appended after replay; independent review required.

Native author replay: strict Lean 4.36/mathlib `lake env lean -t0 -DwarningAsError=true` of MixedAbel117.lean exited 0, 6 finite declarations with only propext/Classical.choice/Quot.sound or fewer; no sorryAx. `python3 -I -B r117_research/verify_mixed_abel117.py` exited 0: 32 arbitrary interval-weight norm bounds, 384 banded rectangle inclusions, 384 all-sign mixed operator norms (two/three factors, joint two-link labels with finite fiber), 432 exact degree-sum exponent identities. The finite test electric weights are explicit rational model weights satisfying the required ratio envelope, not fake Bessel/thermal data.
