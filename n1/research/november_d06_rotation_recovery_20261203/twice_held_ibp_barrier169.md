# R169: cross-exterior obstruction to a structural-only mass IBP

D06 Issue #300 / PR #303; parent a8c4e8e99abf24a1b98b48fd45ecac426eaf90b0; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. R168 twice-retained Hessian and joint angle; R160 signed first-band reduction. Native only. **Not a Wilson–Majorana counterexample.** This rules out a structural-only deduction on the equivalent *unmarked* covariance side, not a deduction using additional Wilson-specific source or affine Ward information.

## Local positive law with exact twice-retained normalized source

Take a 4D periodic lattice, lattice momentum k=ap, forward difference Dμ and λμ(k)=4 sin²(kμ/2), λ=Σλμ. Four independent Gaussian fields Yμ, one on each positively oriented μ-link per site, have strictly positive nearest-neighbor precision
\[
 A_\mu(k)=m^2+(1-s)\lambda(k)+s\lambda_\mu(k),\qquad s=1/100.
\]
Let QY=Σ Dμ*Yμ be the scalar divergence. The law is invariant under translations and hypercubic relabeling of oriented links (including the sign and shift when an edge is reversed); no Wilson reflection positivity input is claimed. At each site take real Z,X with normalized hierarchy Z=QY+β⁻¹/²η and X=Z+β⁻¹/²ξ for independent unit normal noises. This is a smooth, strictly positive finite-range law. Tilt only the **first-edited reader X** by exp〈h,X〉. Direct integration gives the literal relative free energies
\[
 F_1(h,Z)=\langle h,Z\rangle+\|h\|^2/(2\beta),\qquad
 F_2(h,Y)=\langle h,QY\rangle+\|h\|^2/\beta.
\]
Their mass derivatives Z+h/β and QY+2h/β are the exact first- and twice-retained normalized conditional means. Global normalization subtracts only the log MGF, which has bounded Hessian. Both genuine conditional gaps are β in their Euclidean metrics for all exteriors and profiles. Full held/mass Hessians are O(1) since Q has bounded operator norm; both stages have strictly local innovation covariance; centered source covariance operator is bounded by (1−s)⁻¹+2/β, giving uniform unit-profile Gaussian MGF. This is not an obstruction within the fibers.

## Signed H4 at the problematic physical price

The covariance symbol of the twice-held mean is S(k)=Σμ λμ(k)/Aμ(k). The two innovations contribute only a constant 2/β for the full covariance and cannot change its limiting H4, whether kept or subtracted. Take m=o(aK); uniformly on c₁K≤|p|≤c₂K the symbol tends to
\[
 F(\omega)=\sum_\mu\frac{u_\mu}{1-s+s u_\mu},
 \quad u_\mu=\omega_\mu^2,\quad \omega=p/|p|\in S^3.
\]
Put T=Σuμ², H=T−1/2. Sphere averages give EH=0, EH²=1/40: Eωᵢ⁴=1/8, Eωᵢ⁸=7/128, Eωᵢ⁴ωⱼ⁴=3/640 for i≠j by normalized Gaussian polar decomposition. The reciprocal identity gives F=1+s(1−T)+R with 0≤R≤s²/(1−s); since |H|≤1/2,
\[
 E(HF)\le -s/40+s^2/(2(1-s))<-s/80.
\]
Thus the signed quartic harmonic |p|⁴H(p/|p|) has nonzero limiting coefficient. For any fixed, smooth, nonnegative, nonzero radial annular weight, the Riemann sum at PK→∞ gives a nonzero constant times a⁻²K⁸ for this covariance. This diverges at K=a^(1/5)β^(-1/30−η), despite all structural hypotheses verified above. This does not posit that the auxiliary law has the calibrated Wilson affine/two-slot identity. It isolates on the unmarked side a required across-exterior source input.

### The real local heat of the auxiliary law does not erase this held obstruction

Color the fixed-degree interaction graph of the full Gaussian precision with finitely many colors, and average exact heat-bath refreshes of those colors to make a genuine reversible kernel J. This heat edits all layers, including the held Y, rather than freezing its obstruction. A single color consists of conditionally independent coordinates, with Y conditional variances bounded uniformly by the inverse diagonal of A (auxiliary couplings only increase its diagonal). For a unit Fourier or real sinusoidal profile h at k, the held test f=〈h,QY〉 therefore has exact conditional-resampling Dirichlet form 〈f,(1−J)f〉≤CΣμ λμ(k) ≤ C|k|². This uses the coefficient vector Q*h and has no volume factor. At t≈a^(−41/30)β⁻² and |k|≈aK, the signed per-mode difference
    0 ≤ 〈f,f〉−〈f,exp[−t(1−J)]f〉 ≤ t〈f,(1−J)f〉
is o(1) uniformly on the band, even o(a^(2/5)), by the spectral theorem and t(aK)²=O(a^(31/30) polyβ). Thus the H4 coefficient persists under the same-length genuine local all-layer heat **for this held observable**. No correspondence is inferred between these Gaussian color projections and the particular original Wilson mask or affine generator.

## Why normalized score IBP alone does not remove it

Define the Gaussian divergence-with-density by E[g δ_A v]=E〈∇g,v〉. For any square-integrable, possibly nonlinear vector field v(Y) with δ_A v=〈h,QY〉 weakly against affine functions, take g=〈w,Y〉. This forces
\[
 E v=A^{-1}Q^*h,\qquad E\|v\|^2\ge\|A^{-1}Q^*h\|^2.
\]
The same bound on the held component holds for a vector field on all three stages implementing IBP on the held source: test with affine g(Y), so other components do not contribute, and average under the full true law. The constant held field v=A⁻¹Q*h attains the bound for the held marginal. On a real unit sinusoid at k≠0, m=o(|k|), the lower bound is Σμ λμ(k)/Aμ(k)² ≍ |k|⁻². At |k|≈aK this rules out any uniformly polylogarithmic-norm exact retained Gibbs score corrector derived merely from both decimation gaps, a retained Hessian bound, centered MGF, locality of innovations and hypercubic symmetry. It does not rule out a Wilson-specific score analysis or signed cancellation between actual source slots. The original H4 stays open.

Checks: narrow Lean replay for reciprocal algebra and rational price; exact Python for sphere moments and finite angular contrast. They do not mechanize the analytic Gaussian or continuum steps.
