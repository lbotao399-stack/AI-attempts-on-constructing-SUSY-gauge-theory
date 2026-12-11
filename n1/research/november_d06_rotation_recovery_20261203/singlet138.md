# R138 — bounded force-pair quadrature of the true instantaneous electric and full CAR source

Original Wilson–Majorana D06 Issue #300, evidence PR #303, human Renko6626, native Dot Astra lane r138_singlet. Input 10907de7c0c0148059638c48c6026751a5c8bef0, unchanged frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Strict inner subpole on the all-AP even torus, physical neutral weights p_i=λ_i^N/Z, admissible R74 tilings, logarithmic β and both R127 calendars W~P/N (fixed P or P~√N). Separate original signed and contact conventions unchanged. No use of a charged partition denominator.

**Result.** The instantaneous source, not merely its propagated comparison, admits a different representative: both unbounded electric pieces become a finite time-weighted sum of *bounded* true gauge/Fock force pairs at positive internal separations, with the opposite sign from the complete corresponding odd-CAR force sum. The latter sign uses the actual CAR constant of the raw midpoint source, not a generic positivity comparison. The only other terms are the original magnetic/Haar contributions. The exact, externally energy-dependent quadrature costs any prescribed N^(-A) squared error in the entire strict active interval; a fixed-weight Gram version costs an additional O(polyβ W² B0). None of these facts proves the two force sums cancel each other or the remaining terms.

## 1. Source matching, with no projected intermediate or inverse-transfer norm

Pinned original all_slab_majorana_transfer.md e43f6139774cd87ca54f764fa8f9705667c8726c (4),(9),(11),(13),(14) and source_transfer_theorem.md 75324f1cb1179284b54652d2eb2dc8f16e2087a5 (8),(18)–(24); exact repository paths in checker. In this D06 directory: physical_tangent135.md 5ce06f93e14920da28523e5bf823a72d3ac6d4fa (1),(17)–(20); electric_fsum_lead113.md 1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b §§1–3; flip117.md 2f262908c32852321d5754cd941755124641bc73 (2),(6)–(8); ward127.md b2632951aa62365ef79267b0f9095ae3464ac8be (1)–(6); instantaneous_window137.md 16cf5d7f282cb7628dad59de43e33822b77a3940 §§1–2; propagated_short137.md b4811570ede8878ce9fef37165e70deb24cce694 (1)–(4); relative_poisson137.md e732279fef55e70e34c67af5a9b82a6676ac15c4 (P). This proves a two-leg reconstruction using the bare Wilson commutator, *not* a multiplication estimate on the single-column relative Poisson norm.

Use X=kCk, C=JJ*, Y=J*k, T=YY*, X=Y*Y, matching full eigenvectors η_i=Yψ_i/√λ_i. Let O be the actual raw midpoint plus derivative P=D_left+D_right at its anchor (spatial direction and color fixed) or a raw single fermion b=c_k,c_k†. Both commute with the electric k. Define the following actual relative site insertions, on the smooth core:
```
 D_O = ½ J^-1 [O,C] J^{-*}
     = ½(J^-1 O J − J* O J^{-*}).
 [O,X] = 2Y* D_O Y.                                             (1)
```
For P the bracket [P,C] is multiplication by PC; D_P=(G_P+G_P*)/2 with G_P=J^-1(PJ)_mult, not the skew derivative called D_P in R135. Thus D_P in this paper is R135's S_P, a selfadjoint bounded multiplier on the full gauge/Fock space with norm ≤polyβ at each anchor by the true R113 relative derivative bound. For b each conjugate in (1) is a bounded local-relative odd field, the first by the explicit R117 (8) and the second by adjoint of the same formula for b†. These are actual exponentially local coefficients when R113/R117 supplies tails, not ultralocal replacements for C. Neither J nor J^-1 is assumed uniformly bounded in volume. P may be unbounded on arbitrary vectors; fixed-cutoff smooth-core identities on eigenvectors and R113 moments justify all pair sums. Raw b is bounded. The complete roster of O's transforms in the actual adjoint at its site. External states i,j are physical, and internal m runs over the full entering charged output space, not the neutral sector.

Let q_i=λ_m/λ_i, q_j=λ_m/λ_j, u=√(q_i q_j), h=log(λ_i/λ_j), c=cosh(h/2). For any given insertion and its own placement write G_s(O;ji)=Σ_m u^s conjugate(O_mj) O_mi. From (1), on the **matched** eigenvectors,
```
       2√q_i (D_O)_mi = (1−q_i) O_mi .
```
Do not divide by 1−q_i, especially at a tie. Since q_i+q_j=2cu and q_i q_j=u², it follows exactly at every integer s≥1 that
```
       4 G_s(D_O) = G_(s−1)(O) − 2c G_s(O) + G_(s+1)(O).        (2)
```
This is a mixed-pair neutral-external identity for both legs of the *same physical* source. It holds pointwise in i,j with m already summed, not just after thermal diagonal averaging. Products are actual convergent matrix elements (fixed external eigenvalues, bounded positive powers of the compact transfer, smooth input); no product of two independently estimated p-column norms. G_s(D_O) is a Gram on every finite external cut, even at s>0, by inserting T_c^(s/2)D_O η_i/λ_i^(s/2) for each state. That denominator is used on the individual positive eigenvalue only; no claim of a bounded inverse power on the full space.

## 2. Two boundary conditions from the *actual* sources

At each electric anchor the true coupled quadratic electric/Hessian term in the relative Hermitian tangent B has matrix entry exactly −[c G_0(P)+G_1(P)]/(4β), R135 (17),(18). This retains the sandwiched PXP and both outside terms with native coefficients, rather than approximating the two placements at the outset. At each site the full flip has entry −Σ_b G_1(b)/(2r), r=2κ: the true relative flip U_b* has matched entries √q_i (b†)_mi, with b† running over the same full c,c† family. By original CAR,
```
      Σ_(b=c_k,c_k†;k at x) G_0(b;ji) = 6 δ_ij .                 (3)
```
In particular it vanishes on all strict pairs for **every real spatial profile**, not just uniform f; do not subtract it from the actual raw zero-clock contact or omit one occupation channel. At external ties do not reuse the strict offdiagonal formula on diagonal states.

Set g_s=G_s(O), f_s=G_s(D_O). For any sequence w satisfying w_(s+1)=2cw_s−w_(s−1), (2) telescopes by a two-term discrete Wronskian:
```
  w_1 g_0−w_0 g_1
     = 4 Σ_(s=1..L) w_s f_s + w_(L+1)g_L−w_L g_(L+1).          (4)
```
For electric use w_0=−1,w_1=c; for flip use w_0=w_1=1. Explicitly at x=h/2, with U_n= sinh((n+1)x)/sinh(x), U_-1=0, and continuous limit at x=0:
```
  e_s=c U_(s−1)+U_(s−2),      s≥1,     e_s(0)=2s−1,
  k_s=U_(s−1)−U_(s−2)
     =cosh((s−1/2)x)/cosh(x/2),        k_s(0)=1.
```
For s=1 use U_-1=0. Both weights positive at real physical h for s≥1. Because of (3), w_1g_0−w_0g_1 summed over all b on a strict pair is **minus** the entire unsigned flip. Thus the actual electric + flip part of B_f has the following strict representative (sum over sites x with f_x, electric indices i',a and all b at x as in the real source):
```
    − (1/β) Σ_x f_x Σ_(i',a) Σ_(s=1..L_e) e_s(h) G_s(D_P;x)
    + (2/r) Σ_x f_x Σ_b       Σ_(s=1..L_f) k_s(h) G_s(D_b;x).   (5)
```
The two signs oppose each other **in this representation of the strict entries**, unlike the bare two-placement uncentered negative Gram. No inconsistency: the flip's identity (3) changes the diagonal, and no offdiagonal sign followed from the old Gram. Do not claim the h-dependent entrywise weight is a positive Schur kernel. Preserve all raw displaced-source/force Hessian/coincident and EOM contacts; (5) only replaces the separated intrinsic strict entries. Magnetic clover and raw Haar tangent are unchanged. R135 and R133 scalar bounded conversions to the requested logarithmic tangent/physical diagonal and their pre-existing errors retain their original scope; (5) is directly a formula for the two specified pieces of B.

Take L_e=ceil(C_A β⁶)+2, L_f=ceil(C_A β²)+2. On H_ext≤W N^(γ/2), both clocks times H_ext tend to zero also for joint P~√N. For n=L,L+1, |e_n|≤C(L+1) and |k_n|≤C by their exact finite exponential sums. R137 propagated_short137.md's actual P bound holds at both L_e and L_e+1 by the proof for all clocks of this size (not extrapolation from one t). For raw b, its G_t at t≥1 is the actual site flip G_(t−1)(U_(b†)*) exactly. Equivalently apply the same true individual bounded raw midpoint open-line bound from instantaneous_window137.md §2 and Bessel. Both L_f and L_f+1 then have arbitrary prescribed N^(-A) strict p-weighted squared norm after choosing the constant with slack. A factor polynomial in β, the finite roster and the coefficients in (4) do not change this conclusion after that choice. Normalized real spatial Parseval converts the per-anchor bound with no volume loss because no energy/clock weight depends on spatial momentum; σ² K_W dμ≤C p_i throughout the bounded strict interval. The squared error of (5) on the actual complete active interval is O_A(N^-A). A common longer polylog clock also works. The argument only uses R137 clocks and is independently reproducible from them. The separately reviewed R138 packed_openline138.md, when using its strengthened original two-boundary estimate, permits L_e=ceil(C_A β⁴ log(2+β))+2 in the same algebra; neither the force identities nor the preserved contacts change.

## 3. Fixed weights, signed difference of honest positive-clock Grams

There is also a physically priced version with e_s replaced by 2s−1, k_s by 1. For |h|≤H_ext and s≤L_e+1, the exact weights' even exponential expansions and sH_ext=o(1) imply
```
 |e_s(h)−(2s−1)| ≤ C s³ h²,        |k_s(h)−1| ≤ C s² h² .
```
Indeed U_(s−1)=Σ_(l=0..s−1) exp((s−1−2l)x); pair symmetric terms and bound cosh(y)−1≤C y² for bounded y; the k_s ratio uses its displayed cosh formula. These are entry multipliers, so one must bound the true p-weighted squared entries before inserting the sup. Let S_O(v)=Σ_(i,m) p_i q_i^v |O_mi|². The nonnegative spectral moment of the bounded site D_O itself satisfies for t≥1
```
    4 S_D(t) = S_O(t−1)−2 S_O(t)+S_O(t+1).
```
For 1≤s≤L_e (flip L_f), S_D(2s)≤polyβ uniformly by R137 original positive one-input moment interpolation for raw P or b over 0≤v≤ceil(β⁷) or ceil(β³) respectively. For b the R137 native good/bad odd cofactor proof is on the original law, not an assumed fermion norm in the exceptional history. Hence Bessel over physical j at fixed i, then p_i summation, gives
```
   Σ_(0<h≤H_ext) p_i |G_s(D_O;ji)|²
       ≤ exp(s H_ext) ||D_O||² S_D(2s) ≤ polyβ .                 (6)
```
Here G_s(D)=(λ_i λ_j)^(-s/2)〈Dη_j,T_c^s Dη_i〉; multiplying by exp(sH_ext) before applying Bessel costs no factor depending on NH_ext or Hilbert dimension. Finite triangle in actual strict p-weighted ℓ², dividing each weight error by h² and using (6), gives Σ p_i |error/h²|²≤polyβ uniformly per anchor. The true normalized real spatial Parseval applies after the polynomial clock sum. Finally intrinsic dμ≤C p_i/h, σ²≤C h² and K_W≤C min(1,W²/h²) give the squared physical substitution price
```
       C polyβ min(H_ext^5, W² H_ext³) ≤ C polyβ W² B0 .
```
Indeed H_ext≤W N^(γ/2), B0≥W N^(-γ) and W² N^(5γ/2)≤C for W=O(N^-1/2) on both original physical calendars. Keep the explicit first bound outside these calendars. On h≤CW it is O(polyβ W⁵). In the fixed-weight version each roster's internal-time sum is an actual positive matrix on finite external cuts for nonnegative profile before taking the difference; there is no positivity of the full difference for a general strict projection or sign-changing physical Fourier profile.

This supplies the following concrete next test: after including the untouched magnetic/Haar terms and native contact bookkeeping, compare the electric time moment Σ_s(2s−1)G_s(D_P)/β against the opposite-sign zeroth CAR time moment (2/r)Σ_sG_s(D_b) on the same external physical pair, e.g. by a true coupling/source identity. It is now a comparison of specific bounded force pairs at actual positive separations; large-clock suppression alone does not control the early terms of either sum. No cancellation, improved final W-exponent, current conservation, tuned mass, H3 bound, common D10 hierarchy, G entry or milestone credit follows merely from (5).

## 4. Cap-free deep-virtual electric cutoff directly from the bounded force

On any strict external band 0<h≤H≤log 2 and any 0<ε≤1/4 remove from Pψ_i the charged states with q_i=λ_m/λ_i<ε (and similarly from its matched relative-site electric vector). This is a Gram-preserving projection chosen for each uncontracted column, independent of spatial profile. For λ_i>λ_j, the union of the two removed sets in the cross entry is exactly q_i<ε, since the larger absolute threshold is ελ_i. Thus it is a **fixed projector for a given i**; no externally dependent summation of Bessel bounds over all j thresholds. On this removed sector put θ=λ_i/λ_j≤2, q=q_i, so q_j=θ q<1/2. The scalar product multiplier that converts the two bounded site D_P entries back to the true raw midpoint P product by (1) is
```
       4√θ q/[(1−q)(1−θ q)]
       =4 Σ_(n≥0) θ^(n+1/2) q^(n+1)/(1−q).
```
For G_1 multiply by √θ q as well; for the true electric cG_0+G_1 multiply the first term by the bounded c. At each n and fixed i the neutral j entries after removing θ^(n+1/2) are entries of a *single* vector D_P* 1_(T_c<ελ_i) (T_c/λ_i)^(n+1)(1−T_c/λ_i)^(-1) D_P η_i, where the inverse is defined **only** on the indicated projector, never on an uncut tie or the full charged spectrum. Its norm is at most ||D_P||² ε^(n+1)/(1−ε). Bessel over the true neutral j then triangle over n, using θ^n≤2^n, gives uniformly in i (even before thermal averaging)
```
      [Σ_(j:0<h≤H) |removed G_0(P;ji)|²]^(1/2) ≤ C ||D_P||² ε .
```
The G_1 bound gains another ε at the same fixed H, including the genuine site electric rim by matching. No input spin cap, J inverse norm, p_i/p_j or Hilbert dimension. This concerns the deep charged slice only, not all intermediates in (5). For the actual intrinsic external measure, K_W σ² dμ≤ C min(h,W²/h) p_i≤C W p_i on this interval. Full normalized real spatial Parseval and fixed coefficients then bound the removed complete electric piece's physical squared norm by C polyβ W ε². At the partial physical budget, ε=√(W B0) pays C polyβ W² B0. The remaining relative internal gap is at most log(1/ε), in addition to any separately paid near removal. Retaining an arbitrarily prescribed N^-A error instead is possible by reducing ε accordingly. This cutoff does not pay the retained common overlaps.

## Actual bounded verification

Native `lake env lean -t0 -DwarningAsError=true Singlet138.lean` (Lean 4.36/mathlib) passed seven finite declarations including the all-length signed Casoratian telescope; printed only propext/Classical.choice/Quot.sound or fewer, no sorryAx. `python3 -I -B verify_singlet138.py` rechecked nine native file hashes, 96 exact matched-leg identities, 384 exact internal second differences, 256 whole finite boundary quadratures and 64 strict full-CAR sign checks, plus exact deep-tail rational multiplier/truncation guards. The rational model has non-scalar k, non-normal J, different midpoint and site bases, strict/tied and higher/lower virtual examples, and uses a complete finite CAR pair. This is a finite sign/order/endpoint test, not Wilson physical input. Distinct independent mathematical and source review required before reporting acceptance.
