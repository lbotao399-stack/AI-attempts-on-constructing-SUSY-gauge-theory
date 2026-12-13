# R189: first-band scalar anisotropy can be pushed to the 11/5 slow-loss scale

Issue #300 / evidence PR #303, original Wilson–Majorana only; Renko6626, human operator; native Dot math and separately attributed review. Input a4ae70fd046be50e91ca5a23f6d37411dbb0db38; observed main 5a30a25aeb748d2d64b7ccd8c702c519a2b53093; frozen D06 496b64b7c802cf87e13431a8b22630ea45a352a2. Use the actual R134 short-read positive law after the physical signed scalar comparison, even all-AP N⁴, strict homogeneous inner-subpole, β=4 log N, P comparable to sqrt(N), a=P/N, separately centered mass. Not a change of physical regulator or a lift to a sign-changing conditional measure.

**Result.** On the actual first band K=a^(1/5) β^(-1/30−η), the originally normalized quartic angular contrast is unchanged at o(1) after passing to the **actual dense-heat** spectral loss window
```
   0 ≤ loss ≤ δ,       δ ≍ a^(11/5) β^7 (log β)^2 ,
```
with the positive heat multiplier retained. This is a stronger localization than R157's a^(4/3) choice and its direct exponent limit 7/5; it uses the complete Skellam wave expansion, weighting each degree by its own signed angular price instead of enforcing a single pointwise propagation cutoff. The sharper loss window leaves the common angular response unknown. The marked source variation itself is not extended to these long times.

Inputs: R134 [clip](clip_entropy134.md) 910b34a068585baa255d1135b4571d86ac7204f4; R153 [quartic](angular_band153.md) 34f10ebeb6d1f4913c6a9076b62a0f976b66a844; R154 [arbitrary radial review](contrast_review154.md) 534878adba9b36c873b02897aa5055dfc8efdffa; R155 [constant-color box audit](diffusive_review155.md) 55a17445d128d9d81ed4b8add915a7e06d68c522; R157 [dense heat and Skellam representation](relative_dense_heat157.md) c20b65dc98efb3ad37268d173e7770dd4aedcece; R158 [full gradient](transported_heat_ward158.md) 3999db9b06897ba1766b2f9f4e16ce38a6bc39f0 §1; R159 [matched selector](selector_ward159.md) 85100fe317ab4ef948bba5b2b429d0692c968a26 and R160 [same-fiber approximation](dense_emission_gain160.md) 8af4d645b8319a5ab081bc6004d0513cfdaf20c1 §§1,4–5. R188 exact compressed seam identity is available, but use the original short-read positive construction, not its nonlocal low-threshold smooth comparator.

## 1. Same-law constant-box relaxation, with the actual weak-exterior price

Set q_p=N^-2 Σ_x exp(iap·x)(q_x−E q_x) for the actual scalar mass reader, A=I−J with J the actual dense conditional average, H_t=e^(-tA), C_t(p)=〈q_p,H_t q_p〉. R96 cap ||q_p||²≤M_m, M_m≲β^(1/3) at the common selected mass or averaged over individually centered masses; the actual all-field rooted reader bound gives ||q_p||∞≤C N². Define
```
   T_b(C) = a^-2 P^-4 Σ_p b(p) C(p) H4(p),
   H4(p)=Σ_i p_i^4 − |p|^4/2 .
```
Here b is any deterministic, unit-bounded radial selector supported on |p|≤K. No physical assumption about angular regularity of C itself.

Let R be the complete polynomial read radius with a deterministic upper bound comparable to β² log β (include stored-base shifts). For each original fixed dense S and strong held exterior, partition S into M0=O(1) groups of whole boxes of size O(R), using the periodic conflict-graph coloring of R155. Different boxes in one group are farther than R. The original normalized conditional is product across components, not within a box. The fixed-fiber mixed Bochner inequality of R155/R160 applies to the grouped generators: off-group Hessian is bounded by twice the true R134 Hessian, and the gauge mixed part is zero on S. Thus the PSD average J_S of grouped redraws has a **constant** conditional gap above the constants on every strong exterior. Both S and its finite grouped schedules edit the same original compact fields; average each whole translated and proper-rotated schedule. There is no global-gap claim.

Choose n=ceil(C0 β), C0 fixed large, so the (J_S)^n conditional approximation in L² on strong exteriors has error at most N^-20. On the weak exterior each is a Markov L∞ contraction and the integrated full weak probability is ε_N≤C N^(-547/32)+sp. With barJ the same-law average of the n-step grouped relaxations, R160 Duhamel gives
```
    ||(e^(-tA) − exp[-t(I−barJ)])f||_1
        ≤ C t (N^-20 + ε_N) ||f||∞ .
```
This is not operator-norm closeness on all L². A group step has bounded influence radius O(R) and exact zero conditional covariance for readers whose active dependencies touch no common updated component, even on weak exteriors. One barJ step has deterministic range bound B comparable to β R, increasing a constant if necessary, and paired propagation through j such steps (telescoping each original grouped sequence) gives equality to the identity at lag >C B(j+1). Equality concerns the difference pairing, not decay of the underlying Gibbs covariance.

## 2. Pay the signed angle at each exact wave degree, then average

For j≥0 put
```
    s_j(p)=〈q_p, [I−T_j(2 barJ−I)] q_p〉 .
```
The Chebyshev operator has norm ≤1 since barJ is PSD and a contraction. The multiplier is real, proper-invariant, and sup≤2M_m. Its residual kernel has exact range L_j=C B(j+1), by finite paired propagation for every monomial through degree j and T_j(1)=1. For L_j≤cN (fixed small c for oversampling) and a K L_j≤1, the short-lift Bernstein bound of R154 controls its third-and-lower Taylor jets: odd jets vanish and its quadratic jet is radial. The Taylor remainder costs M_m(a K L_j)^4 on the band. For the actual bounded radial b (including changing signs at individual integer radii), the radial jets use the R154 Gauss–Poisson radius-shell bound, giving the remainder (PK)^-1 after the same cap. The estimate is uniform in j since the scaled radial polynomial and its fixed derivatives are bounded when a K L_j≤1. If either size requirement fails, a K L_j is bounded below by a fixed positive constant (if L_j>cN, use aN=P and PK→∞). Then the trivial sup cap implies the same final upper bound, without any short-lift claim on large degrees. In all cases,
```
   |T_b(s_j)| ≤ C a^-2 M_m K^8 [(a K B)^4(j+1)^4 + (PK)^-1].
```
The letter T_b denotes the signed angular functional, distinct from the Chebyshev polynomial T_j. No angle-dependent cutoff is allowed.

The exact R157 identity writes the entire semigroup on barJ as E T_|X|(2 barJ−I), X=Z_+−Z_- with independent Poisson(t/4) counts. No truncation is needed for this angular functional. Its fourth moment E X^4=t/2+3t²/4 follows from the Poisson factorial moments or the centered MGF exp[(t/2)(cosh z−1)]. Thus E(1+|X|)^4≤C(1+t²). Average the per-degree estimate, retaining arbitrary bounded deterministic radial choices. The same-law mode error from §1 is bounded by C N⁴ t(N^-20+ε_N). Altogether
```
   sup_|b|≤1 radial |T_b(C_t−C_0)|
     ≤ C a^-2 K^8 {
            M_m[(a K B)^4(1+t²)+(PK)^-1]
            + N^4 t(N^-20+ε_N)
          } .                                                  (1)
```
The R154 proof's deterministic radius bound is integrated over the exact Skellam distribution; no unproved local L∞ estimate for an individual Chebyshev operator is needed. Taking b as signs of the already integrated shell errors also prices their total absolute sum. It does not price a sign chosen by direction or by sampled fields.

## 3. Critical calendar, real low loss, and small-gradient representatives

Take t=d a^(-11/5)/B², d>0 fixed, B comparable to β³ log β. The angular remainder is O(β^(-1/15−12η)) when M_m≲β^(1/3) (or after its stipulated average), the discrete radial error is O(a^(2/5) polyβ), and the weak price is O(a^(1887/80) polyβ), since 547/16−8−11/5−2/5=1887/80. The strong approximation price is smaller than o(1) with N^-20. These are cutoff/volume estimates for the already peeled-off first band, not a statement for arbitrary physical frequencies. If desired replace d by d β^(2λ) for fixed 0≤λ<1/60+3η, giving logarithmic budget β^(-1/15−12η+4λ). No fixed larger a power is claimed.

For E_δ=1_[0,δ](A) on centered functions, choose δ=D β/t with D fixed large. Because A commutes with H_t, the positive discarded mode contribution is at most M_m exp(−tδ), hence physically negligible after all modes. The retained multiplier is exactly
```
   C^slow_t(p)=|| E_δ H_(t/2) q_p ||² .
```
This uses the actual full dense generator rather than a dilute prefilter that need not commute. The endpoint formula gives δ≍a^(11/5) β^7(log β)^2 for λ=0; any fixed exponent ζ<11/5 is available with δ=a^ζ. A smooth positive loss multiplier equal to one well below δ also suffices, with its own exponentially small tail; we did not differentiate the hard lost band. R158 §1 applies separately to the **bounded unprojected** H_(t/2) q_p and supplies
```
   ||∇H_(t/2)q_p||² ≤ C[e^(-ct) log^4 β + β M_m/(1+t) + β² N⁸ ε_N]
```
(with a harmless 1+log β). Thus representatives of the same still-unknown scalar contrast may be taken with full-link gradient energy O(a^(11/5) polyβ) at the selected mass, retaining the exponentially priced high spectral part if actual boundedness is needed. This assertion is not an H¹ estimate on arbitrary sharp-projector outputs.

**Scope/next.** Apply (1) to the **diagonal unmarked first-band contrast** of R153/R157. When returning to the separate marked quantity W_b(−A_t+I_0), retain the previously proved R160 time and its two physical improvements and motion/contact error budget; (1) alone does not replace the normalized marked affine derivative at longer t or close that quantity. Neither the full marked R160 time, its two changes at independently longer time, nor its cutoff derivative has been extended. Do not infer that the retained slow quartic moment is small, or that R75's raw coarse skeleton predicts these modes, or that R79's different block generator compares to A. Mixed physical bands, outer volume, mass tuning/Spin(4), and D10 remain open.
