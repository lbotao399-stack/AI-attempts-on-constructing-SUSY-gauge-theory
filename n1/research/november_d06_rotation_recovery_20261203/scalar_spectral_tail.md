# Actual physical twice-subtracted axial mass covariance: two spectral tails and the remaining middle band

D06 Issue #300 / PR #303 input c4072e6bf722aa577f8b2b8ba5aeb2ba7b043fb6. Human Renko6626, native ChatGPT Astra astra_measure, independently reviewed by counterexample. Same strict-subpole original Wilson–Majorana at fixed physical period P=Na, β=4logN/K, admitted compatible even N, fixed 0<b1<b2<b_pole, I_N=[−b2/β,−b1/β]. No Ward tune or angular theorem. This note isolates a positive spectral quantity at the actual engineering a^-3 source scale (a^-2 Fourier covariance) and proves both its outer spectral tails vanish at the common selected masses, or in the mass average. It does not bound the middle quantity.

Use mass_selected_variance.md (1),(2), reviewed at above pin, with original signed all-AP logarithmic-coordinate scalar Hessian H and unnormalized discrete Fourier Hhat. In particular Hhat_A(0,0)≥0, its uniform interval average ≤C β^(15/16), and at least half of I_N has Hhat_A(0,0)≤C'β^(15/16). Write L_N=β^(15/16); one common selected m_N in this set is independent of source profile and frequencies. Keep signed_scalar_spectral_bracket.md §§1,3 exact signed chessboard Hhat_A(k)≤Hhat_A(0,0), and native positive axial spectral representation at every fixed transverse lattice frequency k_perp:

Hhat_A(ω,k_perp)=b+d 1_(ω=0)+∫_(s>0) ν(ds)/(4 sin²(ω/2)+s), b,d≥0, ν≥0. (1)

Source owner n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_susceptibility.md@026868f6d646f1f81d6fb867048f63acaa0fe013 Eq3,4, as used by prior reviewed bracket. Separate equal-transfer-eigenvalue cyclic sector d, positive polar contact b; unequal positive transfer eigenvalue pair ratio r∈(0,1) contributes s=(1−r)²/r=4sinh²(|log r|/2). Actual allAP positive trace with full original scalar Hessian signs. Define finite positive static measure μ(ds)=ν(ds)/s; evaluating (1) at zero normal frequency gives

μ((0,∞))≤Hhat_A(0,k_perp)≤Hhat_A(0,0). (2)

Thus selected-mass total μ≤C L_N uniformly ALL transverse frequencies; averaged total ≤C L_N likewise. No new spectral gap assumed, no division by d atom or individual Pf.

Fix positive distinct normal Fourier integers k1,k2,k3 at fixed P and fixed transverse integers k_perp. Let ω_i=2π k_i/N, Z_i,a=4 sin²(ω_i/2)/a²→(2πk_i/P)²>0; for large cutoff these lie in a compact positive interval with uniform separation. Define usual second divided difference across these three Z_i,a, annihilating affine functions. Apply it to a^-2 Hhat_A(ω_i,k_perp). The equal-energy atom absent at positive samples; b canceled. Reciprocal algebra gives exact nonnegative

D_a = a²∫ ν(ds)/Π_i(s+a² Z_i,a)=∫ W_a(s)dμ(s),
W_a(s)=a² s/Π_i(s+a²Z_i,a)
      = a^-2 (s/a²)/Π_i(Z_i,a+s/a²). (3)

This is an actual signed scalar-source susceptibility observable, not a separate free spectral test. Three original normalized Fourier mass-profile Hessian readings determine D_a. It transfers to the physical gauge-only Hessian remainder a^-2 Khat in H3 of frozen_loop_rotation.md: H=K+direct fermion loop ℓ+logmass diagonal q/x plus rare. Exact isotropic local Taylor ellhat(p)=ellhat(0)+B_N|p|²+O(β⁸|p|⁴), |B_N|≤Cβ⁶, from actual B2 moments. For physical fixed samples p=O(a), replace normal p_i² by a²Z_i,a with O(a⁴) error; transverse fixed. Thus a^-2 direct loop+diagonal is affine in Z_i,a up to O(a²β⁸). Finite separation of Z_i,a pays divided difference; rare Fourier error and actual physical AP↔allAP seam comparison superpolynomial after a^-2. Hence a^-2 Khat second divided difference equals D_a+O(a²β⁸)+O(a^p) for every fixed p. Same tag-free polynomial covariance replacement at tag_free_scalar_loop_source.md §1 with rank/mass price; true physical signed AP source retained. Nothing assumed about positivity of gauge-only K as a Stieltjes function itself.

For any selected common m_N, or integrate over I_N with normalized interval measure, positivity gives the two tail estimates directly. For s>0, W_a≤C s/a⁴ by denominator ≥a⁶ Π_i Z_i,a, and W_a≤a²/s² by denominator ≥s³. For fixed η>0 put

s_lo=a⁴ β^(−15/16−η),  s_hi=a β^(15/32+η).

Using (2), low contribution s≤s_lo is O(β^-η); high contribution s≥s_hi is O(β^-2η). Both vanish in the physical normalization. This isolates the actual unresolved transition window [s_lo,s_hi], or gap |log r| between orders sqrt(s_lo),sqrt(s_hi) as both tend to zero; central physical gap order a means s~a². This is not a uniform spectral gap or a bound on whole D_a. No interchange of mass averages with a tuned selection; integrals can be interpreted via the actual positive transfer spectral measure and normalized interval average; inequality pointwise in m is bounded by the measurable actual Hhat_A(0,0;m) of (2).

Write u=s/a², and

M_a(k_perp)=∫_(s_lo<s<s_hi) [u/(1+u)^3] dμ(s). (4)

Because all positive samples lie in a fixed compact interval, W_a comparable to a^-2 u/(1+u)^3 with constants independent a and m. The two tails already vanish, so boundedness of physical twice-subtracted second divided difference is equivalent to M_a=O(a²); vanishing is equivalent to M_a=o(a²), pointwise on selected sequence or for normalized mass-averaged positive quantity. In particular the mass of any fixed central band c a²≤s≤C a² must be O(a²) (or o(a²)), whereas total static mass bound alone is only O(L_N). These are precise quantitative missing source requirements, not proved estimates. Given a positive triplet controlling (4), uniform interpolation remainder after fitting affine at two fixed positive samples follows for all other positive normal sample frequencies in a compact interval: for the Stieltjes part the deviation from linear interpolation equals (Z−Z1)(Z−Z2) times the second divided difference at (Z,Z1,Z2), whose positive kernel comparable to (3) uniformly. At repeated endpoints the interpolation remainder itself is zero. Gauge-only K's direct loop error is separately O(a²β⁸) on fixed compact normal/transverse physical sample frequencies. The assertion is at fixed P discrete physical grid (or specified sample families uniformly bounded/separated), no continuum dense line extrapolation or simultaneous uncontrolled outer period.

This is a tail supplier for the prior twice-subtracted axial spectral condition, not D06 rotational closure: a bounded nonlinear positive spectral limit need not be radial, independently affine axial fits may contain mixed transverse dependence, zero-frequency atoms/hyperplanes and physical contacts still need treatment. Nor does it imply diagonal reflection positivity; no actual middle-band mass or angular cancellation is claimed. Latest owner PR268 5346d006d9a8780863cbc6b6032bbb34d4128bd1 NEAR_POLE_CONNECTED_SCALAR_DENSITY_CONCENTRATION.md estimates compact-band one-slice Ward mass density, not this a² static spectral weight; RG_NATIVE_JOINT_HEAT_ACTION_AND_SCALAR_SOURCE.md freezes exterior native pivots and controls finite-source heat response, not original global spectral moment. No owner overlap/tuned result.

Evidence: actual strict Lean4.36 four scalar identities, standard axioms no warnings/sorryAx; exact Python 700+700+700=2100 divided-difference/tail/interpolation checks. Mathematical source proof independent, not full analytic formalization.
