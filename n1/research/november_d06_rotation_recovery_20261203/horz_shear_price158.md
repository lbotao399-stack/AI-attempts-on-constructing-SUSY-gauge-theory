# R158: the literal E14 one-shear gauge velocity is thermally large even modulo gauge

D06 Issue #300 (open, sole operator Renko6626), evidence PR #303. Original Wilson–Majorana only, input ee2e99f39307da68afda208fcdd4acd9e9e3fb7c, observed main e0db2ff6877dbcad0645d7fe72ad54e410580f7c, frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Native Dot mathematical lane angular158; no Codex or GitHub write. First missing estimate is the nonradial part of the actual marked q–q response; this is a method limitation, not that estimate, a failure of the Ward identity, or a counterexample to D06.

Use the actual smooth positive fundamental R134 law μ_c at real homogeneous strict-inner-subpole mass, on even equal all-AP tori with β=4 log N. Inputs: actual E14 Wilson link tangent (4) and clover definition §1, covariant_translation_stress_dec09.md c0622959cf28b586e86b71bf18abdea4ca146998; actual R152 transverse sine one-shear and complete sources, single_shear152.md 660d61a5ebbb486f89918d2a2c01637cad5f91cf; R134 clip_entropy134.md 910b34a068585baa255d1135b4571d86ac7204f4 for uniformly bounded oscillation of complete logarithmic fermion term on one stored link, with everything else held; R84 single-plaquette moment on the same positive law as used in mask_gap154.md 199289fca28db4431575d9f1cfdf02c29449ab5c §1. The proof is on μ_c only; never use a divided signed conditional.

## Result

For directions ν≠μ, let Y be the complete gauge-link part of the literal E14 ν-displacement with deterministic real periodic ε. For any measurable vertical tangent Z (it need not come from a predetermined gauge transformation), in the fixed left trivialization and product unit-quaternion metric,

    E_{μ_c} ||Y−Z||²_link ≥ c/β ∑_x ε(x)²,
    E_{μ_c} ||Y||²_link ≤ C/β ∑_x ε(x)².                      (1)

Equivalently the pointwise horizontal projection has this two-sided *annealed* norm bound. Constants at large β depend only on the actual fixed conventions, not on ε, N or a fixed admissible mass. In particular the fundamental axial sine of R152, namely the *literal site velocity* ε(x)=H*η(x)=N/(2π) sin(2πx_μ/N) after the half-cell adjustment of η, gives horizontal L² norm comparable to N³/√β. This invalidates an attempt to estimate the true shear by a small absolute link-displacement input to a slow heat gradient bound, even after subtracting arbitrary pure-gauge motion. It does not give a lower bound on the pairing with the actual mass reader or constrain a signed commutator/contact identity.

## 1. True one-link conditional, including radial and transverse variances

Fix all links but one stored fundamental link U. The exact conditional has density relative to Haar on S³ proportional to

    exp(κ ⟨m,U⟩ + F_c(U; held)),    0≤κ≤6β, |m|=1,

because the six Wilson staples are held; at zero total staple choose m arbitrarily. The normalized density ratio to ν_{κ,m} (drop F_c) is bounded above/below by absolute constants by the single-link oscillation bound. Thus for every linear functional L(U), the true conditional variance is at least c Var_{ν_{κ,m}} L(U): use the infimum over constants of the squared-error formula for variance. The same comparison bounds the conditional second moment of ||U−m|| above.

The rotationally symmetric ν_{κ,m} covariance has transverse eigenvalue ≥c/(1+κ), radial eigenvalue ≥c/(1+κ)², and E||U−m||²≤C/(1+κ). For clarity set t=1+κ and write θ=angle(U,m). Its angle density is proportional to e^{κ cos θ} sin²θ on [0,π]. The normalizer is comparable to e^κ t^-3/2, by comparison with θ²e^{-c κ θ²} for κ≥1 and compactness for κ<1. Both intervals [1/8,1/4]/√t and [1/2,3/4]/√t have probability bounded below: there sin θ≳θ and e^{κ(cos θ−1)}≳1. The upper interval gives E sin²θ≥c/t and the transverse result (three equal directions). The two intervals are separated by c/t in cos θ, giving radial variance via the independent-pair variance formula. The upper E||U−m||² follows by the fourth-power θ integral against the same Gaussian bound; κ<1 is trivial.

For any fixed matrices A,B in SU(2) and sign ±, U↦A U^± B is a real orthogonal map of the quaternion space (including inversion for the negative sign). For its output W write M=A m^± B, and use the respective radial and transverse directions relative to M. For κ≤√β the minimum covariance of W is ≥c/β for **every** linear direction. For κ>√β, if |Im M|≤1/2 then any vector w in the imaginary three-plane has squared projection onto the transverse space at least 3||w||²/4, so its conditional variance is again ≥c||w||²/β. For the application W is one of the actual oriented rooted clover plaquettes (not an arbitrary unrelated quaternion word). The above conditional distance estimate and the actual one-plaquette moment E||W−1||²≤C/β give

    E[1_{κ>√β} ||M−1||²]
        ≤ 2 E||W−1||² + 2 E[1_{κ>√β} ||W−M||²]
        ≤ C β^-1/2 .

Thus the inapplicable exterior event (κ>√β and |Im M|>1/2), which is measurable in the held exterior, has probability at most C β^-1/2. No independence of plaquettes and no event at a scaled Wilson mass source are assumed.

## 2. A plaquette test with just one exclusive off-plaquette edge

Work in the ordered (μ,ν) coordinate plane on a torus N≥6. For each x use the elementary (+μ,+ν) plaquette p_x with real normalized trace f_x=Re U_{p_x}, rooted at x, traversed first along e=(x,μ), then along +ν. Its other μ-edge is at x+ν; edges along ν have Y_ν=0. The literal left tangent at e is

    V_e = (ε(x) F_{νμ}(x) + ε(x+μ) Ad(U_e) F_{νμ}(x+μ))/2.

The stored ν-link r at x−μ−ν, oriented from x−μ−ν to x−μ, belongs to the lower-left quadrant of the four-clover about x, but to no other face of that clover. It belongs to no clover about x+μ, x+ν or x+ν+μ: each of those clovers starts at least one cell too far in the corresponding plane coordinate. It is not an edge of p_x. This is the precise exclusive read, not a product decomposition of any conditional gauge law. Under every held exterior of r, the entire r-dependent part of Yf_x comes only from this one face in F_{νμ}(x). In a consistent choice of quaternion units F's contribution of that face is Im(W)/4, W=A U_r^± B. Thus

    Y f_x = b(held) − (ε(x)/8) ⟨Im U_{p_x}, Im W⟩,              (2)

with the sign reversed if the chart uses the opposite oriented p_x (its square is unchanged). Conjugating the clover to x is already part of the face word and can be included in the held A,B; no link is traversed twice in the elementary face.

For each of the four stored edges of p_x, the left gradient of f_x is an isometric transport, up to sign, of Im U_{p_x}. Hence ||∇ f_x||²=4|Im U_{p_x}|², held under the r update. Degenerate configurations U_{p_x}=±1 are null, since conditional on any one link of that plaquette the word is an isometry of a strictly positive Haar density. Define the ratio to be zero on them. By (2), the conditional second moment dominates the conditional variance, and §1 gives on the applicable held exteriors

    E[(Y f_x)²/||∇ f_x||² | outside r] ≥ c ε(x)²/β .

The dependence on Im U_{p_x} cancels before exterior averaging. In particular the failure probability in §1 is unconditional, not asserted for a chosen exterior depending on that direction. Averaging loses at most a factor 1−Cβ^-1/2, resulting in the same bound up to constants.

## 3. Horizontal obstruction and physical scope

Each f_x is gauge-invariant, so Z f_x=0 for every pointwise vertical tangent. Plaquettes with anchors in a fixed 16-color parity mesh are edge-disjoint, including at the periodic boundary, so the normalized ∇f_x vectors are orthonormal off a null set for that mesh. Applying Bessel pointwise to Y−Z gives

    ||Y−Z||² ≥ ∑_{x in chosen mesh} (Y f_x)²/||∇ f_x||².

Choose the deterministic color containing at least 1/16 of ∑ ε², then integrate and use §2. Minimizing by the pointwise orthogonal projection onto the vertical span (measurable in finite dimension) gives the horizontal version. For the upper bound on Y, Cauchy and unitarity give

    ∑_e E||V_e||² ≤ C∑_x ε(x)² ∑_{j≠ν} E||F_{νj}(x)||²,

which is O(∑ε²/β), using the actual single-plaquette moment and (1−c_p²)≤2(1−c_p); only fixed four-face sums are used. The specific R152 sine has ∑_x ε(x)²=N⁶/(8π²) for N≥3 from the exact discrete sine square mean; hence the announced scale.

To see the method implication, even a hypothetical slow gradient budget ||∇ exp(−tA/2) q_p||₂≲√(βM_m/t), with t≈a^(-41/30)β^-2 in R157, does not make the naive absolute norm product for the literal global R152 Y small: its available scale is N³√(M_m/t), so on N≈a^-2 the geometric exponent from N and t alone is −6+41/60=−319/60, before any test-momentum cancellations. Even in a calculation with a separate N^-2 per-mode normalization this geometric exponent is −79/60. No lower bound for a pairing, claim about which normalization applies to all marked slots, or inability of these exact derivatives to cancel is asserted. The original E14 score, Haar part, mixed source contacts, and G_imp in R152 must still be combined before H4 pricing. A possible next estimate would exploit genuine source-correlated/harmonic cancellations or a moving-filtration commutator, not an unweighted metric bound on Y.

The finite Lean and rational replay only check the exclusive geometry, quaternion linear/trace and numerical arithmetic, not the conditional analytic estimate. No status, ownership, score or G change.
