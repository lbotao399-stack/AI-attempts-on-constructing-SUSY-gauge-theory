# Original overlap terminal top: two compressed channels suffice for odd raw damping
5 Dec 2026. Distinct from requiring the terminal averaging map to inject the entire microscopic low subspace. Norms below are in the original fine and terminal Hilbert spaces. The observable is the original same-mass odd raw numerator, before gauge integration. No modified source or vacuum law.

## Exact top compression
Let D be massless adjoint overlap on an original admissible gauge field, nonsingular for now, in the conventional normalization D+D*=2D*D and gamma5 D gamma5=D*. Let Q=Q_b be the literal normalized terminal rows, QQ*=1. It is spin blind and commutes with chirality (between fine and terminal spaces). Let G=D^{-1}, p=Pf(CD), τ=(bc_b)^{-1}, and T=c_b^{r/2} Pf(C(D+τQ*Q)), where r is terminal dimension. Use absolute values if orientation is not fixed. Define
\[
B=QGQ^\ast=I+iK,\qquad K=K^\ast,\qquad\gamma_5 K\gamma_5=-K.
\]
These are exact by the overlap identities, not a continuum normal form. K in chiral blocks is [0 L*; L 0]. Let k1≥k2≥…≥0 be the singulars of L, padded with zeros; fine and terminal chiral dimensions each match. The exact determinant lemma proves
\[
F=\frac{|T|}{c_b^{r/2}|p|}=\prod_j h_j,\qquad h_j=\sqrt{(1+\tau)^2+\tau^2 k_j^2}.
\]
In particular, F≥h1 h2, and no signed cancellation between compressed chiral pairs is possible at this final step. The cancellation can occur inside L and matters there. This formula keeps the genuine Gaussian contacts; replacing T by a vacuum product would erase F.

## Actual source, not a projected replacement
Let u and v be literal fine Hilbert vectors for one odd row/column contraction, including its spin/color/current weights and orientation; write n=p u*Gv. Treat charge conversion and reflected phases as part of the actual u and v. For sums of contractions apply the bound term by term (or use a nuclear decomposition, tracking its normalization). For any terminal α,ζ set e=u-Q*α, f=v-Q*ζ, and define 
\[
E=\||D|^{-1/2}e\|\,\||D|^{-1/2}v\|+\||D|^{-1/2}Q^\ast\alpha\|\,\||D|^{-1/2}f\|.
\]
As G is normal its polar factor is unitary and commutes with |G|; thus the exact mismatch |u*Gv−α*Bζ| is ≤E. The residual can instead be replaced by that narrower exact mismatch, or separated by an exact spectral split. For τ≤1,
\[
c_b^{r/2}|n/T|\le\frac{\|\alpha\|\|\zeta\|}{\tau h_2}+\frac{E}{h_1h_2}.
\]
Indeed ||B||=√(1+k1²)≤h1/τ. This controls the numerator at original source normalization, even if the microscopic near-null rank exceeds terminal rank. If ||α||||ζ||=O(a), τ∼a and k2≥1/(a ε) then the first term is O(ε). The only additional estimate needed for this route is the actual divided mismatch E/(h1h2)=O(ε) (or its top-weighted mean); any undetected fine poles are allowed if this measured original-source residual is small. One compressed pair is not enough in general: in a chiral pair with G=I+i k σ_x, take u,v on the two different chiral terminal basis vectors of norm √a. Then |u*Gv|/F ∼ a/τ as τk→∞. Two equal growing pairs instead give ∼a/(τ²k). This is a sharp algebraic obstruction to a one-pair argument, not a claimed physical one-pair realization.

A low-only reconstruction suitable for sharp-time sources avoids requiring u and v themselves to be close in full ℓ². For Π=1_{|D|<λ}, calculate E by replacing all its vectors by Π-projections in the displayed spectral-weighted formula, then add high mismatch bounded by λ^{-1}(||e||||v||+||Q*α||||f||). If λ∼a and the physical ||u||||v||=O(a), and individual representative and physical norms are comparable, this extra term is O(1), improved to O(ε²) after dividing by h1h2 on the two-channel event. Root/time-slice rows can therefore be kept exactly with only low response approximated, not spatial/temporal-smoothed as part of the observable.

## Physical two-wave test and true-law formulation
Choose two orthonormal terminal spin/polarization wave packets in each chirality, represented by isometries V_±:C²→terminal_±. Their pullbacks Q*V_± are actual transported piecewise block vectors, one common field/history for both. Then
\[
k_2\ge\sigma_{\min}\bigl[V_-^\ast Q(G-I)Q^\ast V_+/i\bigr].
\]
This follows from the singular min-max or approximation-number inequality for compression. Testing the 2×2 *signed* response, not two separate absolute overlap probabilities, ensures independent channels. If one wants spectral-band evidence, Π commutes with chirality and the contribution of 1−Π has operator norm ≤λ^{-1}. Thus a verified lower 2/(a ε) for the Π response, with λ≥a ε, suffices for k2≥1/(a ε). This works with localized or extended eigenstates and any number of mesoscopic cells; fixed top physical resolution only requires the four test packets in the actual terminal rows. A pointwise upper bound on geometric wave number or cardinality of occupied cells cannot replace the signed response or the residual. The test is gauge invariant in singular values when packets transported in the terminal frame (or maximized over packet classes closed under that frame action).

For actual Wilson weight W at β_N, and any measurable physical event E_N on which the inverse and the bounds hold, the triangle inequality gives
\[
\frac{1}{Z_0}\int_{E_N}W|n|\le c_b^{-r/2}\int_{E_N}\frac{WT}{Z_0}\left(\frac{\|\alpha\|\|\zeta\|}{\tau h_2}+\frac{E}{h_1h_2}\right).
\]
using nonnegative top orientation (otherwise use |T|). Uniform bounded actual top mass makes O(ε) pointwise or mean controls suffice. The original source sign is neither selected nor modified; this is an upper bound on raw near-resonant contributions. For singular configurations use polynomial continuity whenever the inequalities extend along nonsingular fields with uniform constants and error control; without this, keep the singular set separate. No claim about positive mass being identical, or that all admissible connected components have nonsingular dense sets. No rare-profile hypothesis and no radial Haar factor is used. The ambient work remaining is to establish a top-weighted high-enough probability/coverage of the signed two-packet condition and the weighted original residual, or else bound precisely the actual complementary raw weight. Prior smooth-toron four-low-mode certification achieves both using full injectivity; this criterion can apply even if full injectivity fails.

## Construct the packet representation without a pointwise smoothness ansatz

Use the exact same-field low spectral metric A = Π |D|⁻¹ Π. To construct α, minimize
`||A^(1/2)(u − Q* α)||² + η ||α||²`, with η>0 fixed at the shell under test. This uses the actual literal row and the actual terminal frame. The unique minimizer satisfies
`(Q A Q* + η I) α = Q A u`. Its two nonnegative squared terms are each bounded by the minimum, computable as
`u* A u − (Q A u)* (Q A Q* + η I)⁻¹ (Q A u)`.
Do the same for ζ with v. This supplies a cutoff-explicit simultaneous certificate for coefficient norms and low mismatch. In the unpenalized least-squares limit the reconstructed low row is the A-orthogonal projection, with norm bounded by ||A^(1/2)u||, but its coefficient vector can be very large; certifying both sides is essential. The ridge can instead be replaced by a constrained least-squares calculation with an a-independent multiple of the physical row norm. No coarse transported row is substituted for the observable in the error estimate. Both the 2×2 packet test and the residual/ridge certificate involve matrices of fixed terminal dimension; computing their projected input responses still requires original fine solves.

## Actual Majorana strengthening: a single nonzero packet matrix element pays both channels

The one-pair example above is only for generic chiral algebra, **not** for the adjoint-Majorana terminal operator. Write C_f and C_t for the fine and terminal spin charge matrices, unitary skew, repeated over colors and sites. The actual SU(2) adjoint parallel transport in Q is real orthogonal and Q is spin-blind, hence Q intertwines C_f and C_t and its Hermitian adjoint is its transpose. The skewness of C_f D gives D^T C_f = C_f D and also G^T C_f = C_f G. Thus B^T C_t = C_t B, which in turn gives K^T C_t = C_t K. With K Hermitian, the antiunitary J = C_t⁻¹ times coordinate conjugation satisfies J K J⁻¹ = K and J² = −1. Each eigenvalue of K, separately including positive and negative eigenvalues, has even multiplicity. Combined with terminal chirality this proves k₂=k₁ exactly, irrespective of the microscopic low rank and without a spectral scale assumption.

In the scalar bound replace h₂ by h₁ outright. A *single* genuinely signed physical terminal cross-chirality packet matrix element of magnitude ≥1/(a ε) now suffices to guarantee both growing top factors. It cannot be replaced by unsigned averages of isolated gauge-dependent components: the signed response between the actual transported packets remains the quantity required. The missing low residual and ambient top-weighted coverage are unchanged. At a genuine microscopic zero, the two-pair antisymmetry is also the reason a true quaternionic multiplet contributes at least quadratic vacuum suppression before removing a single pair. The determinant argument, however, needs only compressed visible response and not full injectivity into terminal space.
