# R139 — actual Fourier Dirichlet sum rule and the one quartic fast-contact coefficient

D06 (Issue #300; evidence PR #303), original Wilson–Majorana strict inner-subpole setup, human operator Renko6626; native Dot research, no Codex. Input 7de1ab2f06c65529921f7749514c649a28f22fe2. This is an improvement of the actual unobserved Langevin H3 reduction, not a change of law, a proof of isotropy, or an OS gap. Keep the original physical normalization and all prior contact terms.

**Results.** The full angular test of the **q-covariance part**, on **every strict mass** (original signed contacts and comparisons keep their original domains), can use the same actual prior slow stochastic cutoff of order a^(2/3) poly(β), improving a^(1/2) poly(β). At selected/averaged masses the full cutoff is of order a poly(β) with no finite-spin shell-stack radius in its cost. In the codimension-at-most-one family with zero quartic anisotropic jet, the cutoffs improve to a poly(β) on every mass and a^(4/3) poly(β) at the selected/averaged masses. At these latter, stricter cutoffs a general test needs just **one additional, explicitly fixed quartic moment of the discarded spectral covariance**. It is not an admissible counterterm to set that moment to zero. This resolves none of the remaining genuine low-spectrum anisotropic response.

## 1. A spatial Fourier source sum rule on the original smooth positive representative

At each homogeneous admitted background mass m set the base profile v=0; nonconstant mass profiles below are derivative directions only. Use the same translation/proper-cube invariant actual μ_c on the connected product of round S³'s as R134 `collective134.md` 97ad7d945335f44be0571344c4142ff9559f9e96 §§2–4, `clip_entropy134.md` 910b34a068585baa255d1135b4571d86ac7204f4 (5); R138 `shell138.md` §4 for H0=d*μd, H1, finite range R=O(β² logβ) and the product-link Hodge estimate (6)–(7). The centered **raw** mark f_x=∂_(v_x) F_c − E_μ ∂_(v_x) F_c, not the shell stack, is a bounded smooth cylinder of radius C R. The expectation is a deterministic scalar in link space. With V=N^4 and the unit site profile h_x=V^-1/2 exp(−2πik·x/N), f̂_k=Σ_x h_x f_x has first Dirichlet moment

    <f̂_k,H0 f̂_k> = E_μ |d f̂_k|² ≤ D_β=C(1+logβ)^4, every k and every admitted mass.   (1)

In fact R134 (5) bounds the real symmetric full mass/link Hessian quadratic form of **F_c alone** by C(1+logβ)^2 times the product tangent's squared norm; its mixed block therefore has operator norm ≤C(1+logβ)^2 by polarization with unit directions. Apply to Re h and Im h separately, whose squared norms sum to one; this bounds the squared norm of the entire link covector at every configuration, **not** a sum of V separate absolute estimates. The Wilson gauge action has zero mixed mass derivative. Smoothness and the compact finite-cutoff elliptic Dirichlet identity then establish (1). Neither bounded equilibrium susceptibility at a chosen mass nor a gap is used.

Fix r≫R log N with ar≤1, r≪N. As in R138 put t=c_p r²/(βR² log N) and Λ=B_p log N/t, selecting constants for any prescribed final polynomial price. Fixed range margins can be absorbed into c_p. Define G_x=e^(−tH0/2)1_(0,Λ](H0) f_x and

    K(h)=<f_0,f_h>−<G_0,G_h>=<f_0,A f_h>,   A=I−e^(−tH0)1_(0,Λ](H0).                 (2)

This is a PSD translation-invariant covariance kernel since A≥0 commutes with translations. The scalar zero eigenspace consists of constants and has no weight here. In particular for each k its unnormalized spatial Fourier transform is the actual quadratic form <f̂_k,A f̂_k>. For u>0, 1−exp(−tu)1_(0,Λ](u) ≤ tu+exp(−tΛ); use 1−exp(−tu)≤tu and add the discarded high heat weight only when u>Λ. Thus uniformly over all strict masses

    0 ≤ K̂(k) ≤ min{ Ĉ_f(k), t D_β + O_p(N^-p) }.                                       (3)

Indeed ||f̂_k||²≤C V from the all-field mark bound; increase B_p beforehand. In contrast Ĉ_f(k) need not be uniformly bounded in m. By R61 `mass_selected_variance.md` (2),(5), at common R61 selected masses or after centering each mass before averaging one can use M_m=sup Ĉ_f with selected M_m or its historical average O(β^(15/16)), by the actual bounded R134 mark and measure comparison. The form bound applies before averaging. Since it is the **removed** PSD kernel K which occurs in the near/far split, its own Fourier estimate (3) suffices. No shell approximation or O(J0^4) cost enters.

For d(0,h)≥r, R138's genuine weighted H1 propagation estimate, with d f_x supported within CR of x, gives |K(h)|=O_p(N^-p). Explicitly the untruncated part is ∫₀ᵗ <df_0,e^(−sH1)df_h>ds. The two supporting link layers have distance ≳r/R, single-slot gradient norm O(√D_β) by the same Hessian, and weighted evolution ≤exp[−η c r/R+Cβη²s], η=C_p R log N/r. Choose t as above, giving polynomially small integrated tail; t≤N² is harmless. The high heat part in (2) contributes at most exp(−tΛ)||f_0||||f_h||. Constants are chosen in advance for the volume and a^-2 (and fixed polynomial moments, below). None of this establishes pointwise decay of the retained covariance.

## 2. The full test at each mass

Write ψ̄(z) for the proper-hypercubic average of φ(z)−φ(Q^-1 z) with R61's smooth compact guard, and use the prior fixed-P or joint P~√N calendars. Its jets of degrees 0 through 3 are zero. Choose a smooth radial χ(h/r) equal to one for distances below r and supported within 2r (equivalent norm margins immaterial). The normalized lattice Fourier ℓ¹ norm of χ ψ̄(a·) is at most C_F(ar)^4 by R61's rescaled test and Poisson summation. Therefore the full physical difference between the original positive covariance angular read and that of G is bounded by

    |a^-2 Σ_h K(h)ψ̄(ah)| ≤ C_F a² r⁴ min(M_m,tD_β) + O_F,p(N^-p).                      (4)

Use (3) for the near term and pointwise (2) outside; β and discretization tails are budgeted as in §1. With r=floor(a^-1/3), a²r⁴tD_β≤C D_β/(βR² log N)=o(1). The resulting common Λ=O_p(a^(2/3)βR² log²N) works for every strict mass. This is an actual exponent improvement over the previous uniform q-only r~a^-1/4. At R61 selected masses or individually centered average, take r=floor(a^-1/2 β^(-15/64−η)), η>0, for O_F(β^-4η) cost and Λ=O_p(a β^(15/32+2η+1)R² log²N). No tuned-mass selection follows. Transfer the **bounded raw angular functional** back to the signed comparison with its original domain/error terms; never run this diffusion on a signed measure.

## 3. Exactly one quartic channel, with a stricter slow spectral scale

Let P4 be the homogeneous quartic Taylor polynomial of ψ̄ at zero. It is of the form γ_F H4(z), where

    H4(z)=Σ_{i=1}^4 z_i^4 − |z|^4/2,     γ_F=2P4(1,0,0,0).

Paired sign flips force quartic monomials to be all even or all odd. The only all-odd monomial z1z2z3z4 changes sign under a transposition accompanied by a single sign flip (a proper cube symmetry). The remaining coefficients are permutation symmetric, hence span |z|⁴ and Σz_i⁴. The spherical average vanishes degree by degree for the genuine rotated-test difference and also after the finite-group average. In four dimensions the spherical mean of Σz_i⁴ is |z|⁴/2: equivalently its Laplacian is 12|z|² versus 24|z|² for |z|⁴, so H4 is harmonic with zero spherical mean. Inversion is proper, hence there is no quintic term either. The smooth rescaled family χ(h/r)[ψ̄(ah)−γ_F a⁴H4(h)] now has Fourier ℓ¹ norm ≤C_F(ar)^6 by the same Taylor, derivative and Poisson argument (derivatives ≤6 by Taylor and above 6 by ar≤1). In particular retaining the **actual** number

    κ_(N,m)=a² Σ_h χ(h/r) H4(h) K(h)                                                    (5)

gives the decomposition

    a^-2 Σ C_f(h)ψ̄(ah)
      = a^-2 Σ Cov(G_0,G_h)ψ̄(ah) + γ_F κ_(N,m)
        + O_F(a⁴r⁶ min(M_m,tD_β)) + O_F,p(N^-p).                                     (6)

Here K, G, t, Λ and r on the right correspond to one and the same chosen cutoff, independent of F. Equation (5) uses the centered fine-lattice lift of h; the cutoff support lies well inside a fundamental domain. The far discarded component was bounded for the true ψ̄ and is paid; no absolute fourth-moment estimate on the slow modes or on C_f is used. Equivalently varying χ outside the common near range changes κ only by the previously budgeted superpolynomially small price for these polynomially weighted finite sums. Do not subtract or fit κ independently in the original signed theory.

At **every** strict mass take r=floor(a^-1/2), obtaining a⁴r⁶ tD_β≤C D_β/(βR² log N)=o(1) and Λ=O_p(aβR² log²N). On common selected masses or the individually centered historical average take r=floor(a^-2/3 β^(-15/96−η)), η>0. Now a⁴r⁶ M_m=O(β^-6η) and Λ=O_p(a^(4/3)β^(15/48+2η+1)R²log²N). If γ_F=0 this pays the entire fast functional at those stricter cutoffs. Otherwise (6) identifies precisely the one extra scalar per cutoff/mass for **all** tests at once. It need not be small, and even if it is small, the slow functional remains unpaid. Full rotational restoration, hypothetical uniform Poincaré, OS transfer spectra, and source tuning remain outside this result.

**Native verification boundary.** `python3 -I -B r139_research/verify_hodge139.py` passed five exact Git blob pins, four normalized spatial Fourier mixed-source energy fixtures, 1,080 rational finite heat-envelope tests, 175 exact quartic invariant reductions covering all 35 quartic monomials and the full 192-element proper signed-permutation group, and 60 scaling/contact checks. Native Lean 4.36/mathlib `lake env lean -t0 -DwarningAsError=true Hodge139.lean` passed eight declarations including the literal exponential multiplier envelope and mixed-block polarization; each prints only propext, Classical.choice and Quot.sound. The initial minimal import did not supply the real instances; adding the actual real/exp imports and strict replay resolved it. These finite checks do not certify μ_c, the analytic Hodge propagation, or H3 closure. The stated historical β^(15/16) selected/centered-average Fourier envelope is sufficient; sharper separately justified pressure-selected inputs can be substituted in (4),(6) without changing the stated exponents of a.
