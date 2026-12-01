# E07: A common-weight cap contrast and a quantitative obstruction to bounding the whole exterior absolutely

Independent cloud-local result by OpenAI ChatGPT (Dot), human operator Shaoyang Guo. Uses the original Stage30 negative-mass 3⁴ thermal fixture and the [strict pointwise interval](./e07-stage30-cubic-interval.md). This is a new local **unnormalized** Haar numerator result using the actual physical density. It is not an evaluation of the original full source integral or of the whole physical partition function.

## Physical contrast with one denominator, not four

Let b(U)=Im C_B[2,0](U) for the exact isolated ordered one-internal-pair source term with its true pointwise oriented physical Pfaffian normalization on the regular small-link ball. Let w(U)=exp(−S_W(U))N(U) at g=1, where N is the signed oriented normalized physical Pfaffian. On the particular small-link ball N>0 by the previously certified thermal accretivity, but no assertion is made here about its sign on the complement.

Around each of the four original commuting rectangle corners, take an independent product of 324 equal fundamental chord caps of radius ρ=10⁻²³; call them A₀₀,A₁₀,A₀₁,A₁₁. They are disjoint and have exactly the same positive reference product-Haar mass μ by bi-invariance. Define a localized gauge-fixed field-space contrast

    I_cap = Σ_{α∈{00,10,01,11}} η_α ∫_{A_α} w b dHaar,
    η=(+1,−1,−1,+1).

All four terms use the original unnormalized numerator density and **no** individual per-cap partition denominator. The contrast can be inserted into a fixed-cutoff normalized expectation as I_cap/Z with a single original Z if that Z is known nonzero by independent means. This packet does not certify the sign of Z. Its strict result is

    I_cap / (μ w(U₀₀)) ∈ (−1.34×10⁻¹³, −1.33×10⁻¹³).

Here μ and w(U₀₀) are strictly positive scaling anchors, not separate expectation normalizers. The supports themselves are stated in the fixed link chart, not asserted to be gauge-invariant regulator modifications. The underlying source is gauge-invariant and the Haar integration uses all gauge links even though this diagnostic localization picks a chart.

## Certified actual relative weights at the four corners

All four corner fields remain Abelian with the same original temporal seam. The neutral Wilson determinant does not vary. In each of the two charged sectors, the variation from U₀₀ is supported on the four endpoint sites of e,f, giving 16 spin coordinates per charged sector. If E is this restricted perturbation and G₀ the baseline inverse, the exact determinant lemma gives det D/det D₀=det(I+E G₀|_endpoints) in each charge sector. Positive physical Pfaffian on this particular domain fixes the branch of the half log determinant.

The replay uses the exact rational phase and inverse residuals from the pointwise interval note for the small endpoint matrices. The exact and approximated products both have norm less than q=0.06. For dimension d=16, the trace-log series tail after eight terms is bounded by d q⁹/[9(1−q)], and replacing the exact product by a fixed-point one of operator error δ costs at most dδ/(1−q) in the truncated trace sum. Apply one half of the sum and take the real part for the normalized oriented Pfaffian's log ratio. The actual Wilson action is evaluated on each literal wrapped plaquette using the same rational Taylor phase enclosure. No pointwise Pfaffian signs are inferred from a determinant magnitude away from the certified regular branch.

At the three nonbase corners the certified log-weight centers relative to 00 are approximately −0.0004313613054, −0.0005871168572, and −0.0008499446260, with log error below 1.906×10⁻¹¹ each. Rational exponential enclosures and the earlier exact b intervals give centered weighted contrast −1.3348358566×10⁻¹³ with error below 6.49×10⁻¹⁷. To enclose the true cap integral, use the isotropic bounds |Δb|≤41860ρ and |Δlog w|≤(8273+7776)ρ, equal cap volumes, and the proven bound w(U_α)/w(U₀₀)<3. The strict interval above follows by exact rational comparisons. The result includes orientation, actual Wilson factor and true support volume; it is not a synthetic discrete replacement for these integrals.

## The complement that would need to be controlled

For any proposed decomposition of a full signed source numerator with the local contrast as one summand, a direct dominance proof would need a **signed remaining integral** of the correct operator/order and weights small enough compared with |I_cap|. An upper bound on the absolute exterior is sufficient in principle, but is impossible at these chosen caps. The following lower bound demonstrates the obstruction without claiming the remaining integral has either sign.

Take the product of much larger radius-10⁻¹⁶ reference caps around U₀₀, then remove the small cap A₀₀. It is entirely outside the four-cap support, because the other corners differ in at least one link by more than .005. The old certified pointwise b(U₀₀) interval and the isotropic slope prove |b|>5×10⁻¹¹ throughout the larger product. It lies inside the positive branch: all 972 singular values of D are at least .47, hence N≥.47⁴⁸⁶. Each fundamental plaquette is within .04 of identity in the .01 full link ball, and its action term equals twice the squared chord. Thus S_W<2 and w>.47⁴⁸⁶/9. On the tiny caps w≤9⁴⁸⁶ and |b|<193.

For small d the exact normalized SU(2) chord-cap mass lies strictly between .21d³ and .22d³, from the sine bounds in the [one-link Haar preflight](./e07-stage30-haar-cell-preflight.md). Raising these to the 324th power gives separate rational lower and upper bounds for the respective product sets. The replay verifies that the positive lower bound on the integral of |w b| over just the larger exterior body is **more than 10⁶⁰⁰⁰ times** the upper bound on the integral of |w b| over all four tiny caps. These are actual Haar reference volumes and true physical weight bounds. The comparison rules out an exterior-control route based only on absolute integral domination for these caps. It neither rules out signed cancellation nor proves it; a genuinely useful continuation requires signs, larger support or cancellation estimates tied to the full operator, plus an independent partition denominator argument.

The argument does not purport to express the ordinary full original source as the local contrast plus a simple same-sign exterior. If a different full observable is desired, its test function and support must be fixed first, and its actual exterior analyzed rather than inferred from the cap signs. For the localized contrast itself, there is no exterior by definition.

## Replay

    OPENBLAS_NUM_THREADS=1 python3 e07_stage30_weighted_corners.py

The companion [frozen output](./e07_stage30_weighted_corners.log) records all weight and source enclosures and the absolute-mass comparison. Proposed floating solves are verified by exact residuals inherited from the local interval implementation. No gauge Monte Carlo, full Haar integration, partition sign inference, network, credentials, or GPU was used.
