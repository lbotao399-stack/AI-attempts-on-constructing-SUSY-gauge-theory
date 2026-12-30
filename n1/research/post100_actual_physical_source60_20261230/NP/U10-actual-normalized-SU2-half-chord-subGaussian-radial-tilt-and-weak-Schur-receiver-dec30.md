# Actual normalized SU2 half-chord linear/radial joint mgf and nonlinear weak Schur receiver
Research contribution (np_twist). Research-only actual raw noise lemma on the original §7.1 conditional normalized radial kernels, with D01 exact radial ratio 29420/95fee, B1 actual curved weak joint row 4468 and U10 proposed localized Gaussian Schur. No Gaussian replacement of the physical law; mathematical auxiliary Gaussian only. No full all-depth adaptive transfer or charged occurrence/score.

## 1. Exact sharp subGaussian of actual noise, including a radial tilt
Represent a genuine raw SU2 noise q=V_b Q_b^-1 as unit quaternion (q0,Y), Y∈R³ its imaginary part, s(q)=1−q0=|1−q|²/2. Its exact conditional density on normalized sphere Haar is Z_t^-1 exp(−t s(q)), t=β κ>0, under actual held prior/predictor tags. Put Ẑ(t)=∫ exp(t q0) dHaar(q), so Z_t=e^-t Ẑ(t). Haar on the unit S³ is invariant under O(4). For any real v∈R³ and 0≤h<1,
 E_t exp(v·Y+h t s)
   = exp(h t) Ẑ(sqrt((1−h)² t²+|v|²))/Ẑ(t).
This identity is exact on the ORIGINAL normalized raw noise (including strong values). Since d log Ẑ(t)/dt=E_t q0≤1, the ratio between the numerator at square-root argument and Ẑ((1−h)t) is at most exp(|v|²/[2(1−h)t]). D01 exact radial normalizer ratio Z_{(1−h)t}/Z_t≤(1−h)^−3/2 then gives
  E_t exp(v·Y+h t s) ≤ (1−h)^−3/2 exp(|v|²/[2(1−h)t]).        (1)
In particular at h=0 the actual Y is exactly subGaussian with covariance proxy t^-1 I for ALL linear real functions, not a Taylor approximation and no normalizer/volume loss. The radial entropy factor for a SMALL h is only exp(O(h)) per bond. The same holds in any prior-measurable actual rotated frame since the law is radially invariant.

For any true deterministic roster of m simultaneously sampled positive current bonds, the actual conditional noises independent given the prior predictor/tags. Write z=(√κ Y_b)_b and X=Σ_b s(q_b). Then
  E[exp(v·z+h βκ X)|prior] ≤ (1−h)^(-3m/2) exp(||v||²/[2(1−h)β]).              (2)
No requirement of a weak noise event to prove (2). It may be applied after dropping such event from a nonnegative upper integrand. The same conditional law on the original bare-measurable Π or σ_x is retained; later fermionic source tilt requires its genuine joint mark, not this bare-only identity.

## 2. Exact linear quadratic Schur with actual radial noise
Let A,L be real matrices on actual chosen prior curvature space and true noise rows to a final tested real row space of dimension d, deterministic conditional on the same held prior. Let x the original prior curvature vector. For α≥0 with α||L||²/(1−h)<1, use the mathematical standard real Gaussian g in output dimension d:
 exp(αβ ||Ax+Lz||²/2)=E_g exp(sqrt(αβ) g·(Ax+Lz)).
Tonelli and (2) give the exact conditional upper
 E[exp(αβ||Ax+Lz||²/2+hβκ X)|prior]
 ≤ (1−h)^(-3m/2) det(I−α LL^T/(1−h))^-1/2
       × exp[(αβ/2) x^T A^T(I−α LL^T/(1−h))^-1 A x].          (3)
This is Gaussian integration only for the AUXILIARY scalar identity, not an assumption of Gaussian physical noise or replacement of actual normalizers.
If [A,L] has norm≤s_0 and α s_0²/(1−h)<1 then
 A^T(I−α LL^T/(1−h))^-1 A≤s_0² I.
Indeed normalize both matrices by s_0, use ĀĀ^T≤I−ĻĻ^T≤ I−(α s_0²/(1−h))ĻĻ^T, then contraction after the positive inverse square root. Determinant entropy is at most (1−α s_0²/(1−h))^-d/2, or sharpen by replacing d with Tr(LL^T)/s_0² via convex chord bound on −log(1−u λ). It depends only on tested output image, not full noise roster, except the explicitly chosen radial tilt h m. At h=0 and exact s_0=1 the initial energy price αβ||x||²/2 is not inflated.

## 3. Actual curved weak one-step receiver (nonlinear radial error retained)
Use EXACT B1 4468 finite true covariant raw receiver M=[A,L] from fine half-chord face vector x to coarse tested face roster, noise ξ=principal log q left convention. Same original preselected κ meeting flat joint contraction; M depends on actual prior U,W=Q(U), NOT on current radial q. Under genuine weak prior protecting and IMS test hull, its norm s_0≤1+C(W0²δ+W0^-1). All actual inverse paths/frame coefficients held. On the true event current chords n≤Cδ and branch valid, ξ−Y=O(δ²)n (q0>0), fine half-chord x bounded by true chords, coarse half-chord/action conversion 1+Oδ². Apply actual 4468 nonlinear remainder bound and fixed incidence with Y instead of ξ (extra Oδ² error). Let ε=C(δ+W0²δ+W0^-1) sufficiently small. Then actual raw coarse tested action satisfies the pointwise bound
 E_c ≤ (1+Cε)||Ax+Lz||²/2 + Cε [E_f+κ X],                    (4)
where E_f is the original full required fine action roster, X original radial action roster, and z=√κ Y. Indeed residual norm≤Cδ sqrt(2E_f+2κX); Young with parameter comparable ε, then convert actual coarse half-chord to chord. No nonweak output assertion. All actual full test supports of 4468 still required, no clipping or repaired scalar substitution.

Take fixed θ∈(0,1) and ε sufficiently small relative to 1−θ. Put α=θ(1+Cε), h=Cθε with the constants of (4), so α s_0²/(1−h)<1. Conditional on the actual weak prior (and its genuine branch tags), the expectation restricted to the true current weak event obeys (drop the event only after the positive domination by RHS of (4))
 E[1_weak exp(θβ E_c)|prior]
 ≤ exp[θβ(1+C_θ ε) E_f] (1−h)^(-3m/2)
        det(I−α LL^T/(1−h))^-1/2.                              (5)
Use ||x||²≤2E_f in (3). This is a genuine raw nonlinear weak-local Schur bound with noise error entropy O_θ(ε m) and linear noise entropy controlled by tested output rank d. No multiplicative factor from a mere Gaussian approximation; initial energy inflation only actual weak error. It can be multiplied by any nonnegative prior/bare local charged trace measure compatible with actual normalized noise law, as in D01 95fee. A separately future-selected event is not inside conditional law; it is dropped only on the positive upper side.

## 4. Exact deterministic multistep linear analogue and adaptive limit
For a sequence of FIXED linear maps x_j=A_j x_{j-1}+L_j z_j with [A_j,L_j] contractions, actual conditionally normalized radial variables in genuine prior frames, and coefficients independent of those noises (deterministic or held at initial conditioning), the total concatenated map [A_total,L_total] is a contraction: inductively A_total A_total^T+L_total L_total^T≤I by composition. Apply the joint linear mgf to the full fixed filtered noise list before Gaussian integration, using actual minimum β if rates vary. Then determinant cost genuinely controlled by FINAL tested rank, no prior roster entropy for h=0. This exact statement remains true for deterministic small loss maps after rescaling by the product of their actual norm bounds. For a verified nonlinear remainder that really bounds the FINAL output by that same deterministic linear filtered array plus ε times full true input/noise norm, (4)–(5) analogously cost O(ε) times total noisy roster count; this requires that actual uniform nonlinear comparison as an additional supplier.

For the genuine later adaptive predictor trajectory, A_j,L_j depend on earlier raw noises; propagating the Schur quadratic from a later step back would then create an operator depending on the earlier noise being integrated. One cannot simply use the deterministic concatenation or a scalar concentration theorem to remove that dependence. Applying (5) as a norm inequality with original backward hulls is legal under true nested weak tests but its determinant rank costs accumulate at earlier output rosters. The missing all-depth source is an actual localized spectral/quadratic tilt transport through this adaptive history (and its true nonlinear/gauge chart/mask and normalized connected source), or a genuine fixed comparison with controlled remainder. No conclusion about κ if not preselected, general rough/repair histories or full physical charged event occurrence. No score.
