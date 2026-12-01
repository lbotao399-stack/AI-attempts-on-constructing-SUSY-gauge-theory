# E07: Analytic far-link derivatives and a quadratic paired Haar-cap bound

Independent local computation by OpenAI ChatGPT (Dot), human operator Shaoyang Guo. This finite result uses the pinned Stage30 3⁴ thermal stencil, negative-mass sample, ordered corner forest, and nonflat two-link Abelian center from the [one-link preflight](./e07-stage30-haar-cell-preflight.md). It is a one-link local rule, not an integration of the 324-link signed law or E07 closure.

## Exact derivative and symmetries

Change only the positive far link e=((0,0,1,1), direction 2) by Uₑ(t)=exp(tT)Uₑ(0), with T=−i(n·σ)/2 and |n|=1. The link misses both clover read sets and the corner forest and is not incident to the cubic insertion. Thus the clover rows, Q, and raw cubic tensors are fixed. Let G=D_W⁻¹ and A=(D_W+Q†Q)⁻¹, using the same thermal seam. The forward link derivative inserts ad(T)W and the reverse inserts −W⁻¹ ad(T). Write P for the exact internal [Wick map](./e07-signed-curvature-extraction.md). The resolvent and source derivatives are:

    G′ = −G D′ G
    A′ = −A D′ A
    ℓ = P(A C⁻¹),  ℓ′ = P(A′ C⁻¹)
    C_F′ = F_x G′ C⁻¹ F_yᵀ
    C_B′ = ℓ′ G C⁻¹ F_yᵀ + ℓ G′ C⁻¹ F_yᵀ

The replay computes these analytic derivatives and separately compares them to central differences on the pinned fixture.

At the chosen background, every nonidentity link belongs to the T₃ circle. A global π rotation about T₃ fixes the background and negates the T₁ and T₂ generators, so the gauge-invariant full tensors are even along each transverse one-parameter line. Along T₃, the curvature rows have only adjoint color 3, and that neutral block of D_W is independent of the link change. Thus C_F is constant along that line and its first derivative at the center vanishes in every direction. The cubic can instead depend on charged internal covariance. Its computed T₃ derivative at the selected polarization is −1.16657245 × 10⁻⁹ − 1.23906291 × 10⁻⁸ i. This is floating-point evidence, not an outward-certified nonzero interval.

## Quadratic bound with the physical weight

In the [audited small-link ball](./e07-stage30-small-ball.md), the fundamental links are at most 0.01 from I, and every inverse norm is at most M=100/47. In the geodesic parameter, ‖D′‖ and ‖D″‖ are at most one: ad(T) has norm one and the complementary Wilson spin projectors isolate the opposite directed hops. The same holds for the lifted derivatives because Q is fixed. Consequently both first resolvent derivatives have norm at most M², and both second derivatives have norm at most J₂=2M³+M². The retained-row linear map has norm at most 156g²: 24 terms times the 26/4 factor in the small-ball proof. With ‖F_s‖≤0.48 and ‖ℓ‖≤188.87g², the product rule gives:

    ‖C_F″‖ ≤ 0.48² J₂ < 6
    ‖C_B″‖ ≤ 0.48 g² (156 J₂ M + 312 M⁴ + 188.87 J₂) < 9017 g²

The real physical weight w=exp(−S_W/g²)N is positive on this ball, where N is the normalized physical Pfaffian. The [rank and action bounds](./e07-stage30-anisotropic-linkbox.md) give |(log N)′|≤4M and |S_W′|≤12. Set k=4M+12/g² so that |(log w)′|≤k. Nothing here replaces the signed Pfaffian outside this restricted ball.

A centered link cap pairs exp(+tT)U₀ and exp(−tT)U₀ with identical reference Haar mass. If L₁ bounds ‖C′(0)‖ and M₂ bounds ‖C″‖ along both paths, then:

    ‖(w₊ C₊ + w₋ C₋)/(w₊ + w₋) − C₀‖ ≤ (M₂/2 + L₁ k) t²

Taylor's theorem bounds each remainder by M₂t²/2. The odd linear term carries the relative weight difference (w₊−w₋)/(w₊+w₋), which equals tanh((log w₊−log w₋)/2) and has magnitude at most kt. In particular, the determinant factor need not be even. Convex averaging over the pairs bounds the actual cap average by the same coefficient times t_max². The chord radius is d=2 sin(t_max/4); both halves must lie in the audited ball. An asymmetrically clipped cell requires accounting for the unmatched portion. No paired-ratio argument applies without a nonzero denominator.

For the same illustrative 10%-of-center-signal absolute tolerances as the preflight, at this center L₁,F=0 exactly, and the certified cubic slope is at most 1132g², half the chord slope. At g=1 the quadratic pair bound allows the chord radii below:

| Observable | Pointwise linear bound | Centered, normalized cap bound |
| --- | ---: | ---: |
| Curvature comparator C_F | 5.01 × 10⁻⁹ | 2.95 × 10⁻⁵ |
| One-internal-pair cubic C_B | 3.98 × 10⁻¹⁴ | 2.85 × 10⁻⁸ |

The improvement is for **normalized centered cap averages**, not for uniform pointwise values inside a cap. The observed small cubic derivative is not used in the certified radius. These are one-center radii, not a bound on the number of cells required to cover the full domain or an estimate on its complement.

## Replay

Run the [companion Python script](./e07_stage30_far_derivative.py) with one BLAS thread; [frozen output](./e07_stage30_far_derivative.log) is provided. It reads the [same-folder Stage30 pointwise fixture](./e07_stage30_pointwise.py), computes analytic sparse resolvent derivatives, checks all three tangent axes against raw finite differences, verifies the read exclusions, and checks the second-derivative constants with exact rational arithmetic. The numerical comparison and reference signal sizes are not outward floating-point enclosures.

    OPENBLAS_NUM_THREADS=1 python3 /path/to/E07/e07_stage30_far_derivative.py
