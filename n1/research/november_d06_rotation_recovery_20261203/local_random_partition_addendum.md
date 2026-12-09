# A bounded-radius random fine separator with exact far mask independence

R110 addendum to [mask_inversion_candidate.md](mask_inversion_candidate.md) and the actual K-score conditional Ward; same D06 Issue #300 / PR #303 input `14cff7c154226b0d755d6399a4a3b4127a019de0`, original Wilson–Majorana, operator Renko6626, native Dot root derivation, independent review. No Codex. This strengthens exact mask removal: the remaining physical angular test is the **original smooth test**, not a rapidly oscillating inverse-mask weight. The underlying source covariance is still unknown.

## 1. Construct an independent geometric separator, not a change of gauge law

Work on the periodic fine site torus with d∞ periodic max-coordinate distance. Let integer R be larger by a fixed factor than all complete read diameters and offsets of the R78 action, full q_x,D_x,j_x,T_x, fine differentiated incident bonds and original first K factors (including their U-dependent normalizers). R=polyβ. Choose integer b≫R+β, b<N/16, eventually b≈a^-1/2 β^-L for a sufficiently large *fixed* L. At each fine site independently place a seed with probability θ=β⁴/b⁴, and attach independent continuous uniform priority labels to all sites (used only to break ties; probability of a priority tie is zero). This geometric auxiliary is independent of fine U, retained V, all original source insertions and physical mass. No field is resampled.

At every site u assign label σ(u) to its nearest seed in d∞ of radius b, resolving a distance tie by its unique independent priority; if no seed exists there assign ⊥. This assignment is equivariant under torus translations and proper signed coordinate permutations. For each seed s define an interior I_s consisting of all stored fine links with base u such that the entire base-site ball B_R(u) has the same nonnull label s. Hold S the complement of their union (including all unassigned sites). These are deterministic link sets at fixed seed realization, not events in the physical gauge law. If two links in different I_s,I_t had bases at d∞≤2R, the two integer radius-R balls would intersect (their product coordinate intervals overlap also across the periodic seam), contradicting distinct constant labels. Thus each actual action factor or K factor reads at most one interior, by the chosen R. All base points of I_s lie within b of s, so every interior has diameter ≤2b and its complete factor-neighborhood within Cb; there may be multiple components of a given I_s, which only strengthens independence. No regularity/connectedness assumption on the Voronoi boundary is used.

Set m_x=1 when the ball B_{2R}(x) has one common nonnull label; otherwise zero. Every differentiated near-anchor link has its base within R of x and its B_R ball in B_{2R}(x), hence belongs to that same I_s. All other required complete local reads also meet only that I_s, or held S, by R. This is the eligible mask for the entire R103/R110 Ward and local K compensation, not just the center source read. In particular m_x depends **only** on the seed uniforms/priorities within B_{b+2R}(x).

## 2. High active probability and strict finite dependence

The probability p=E_seed m_x is independent of x and all masses. A sufficient event for m_x=1 is a closest seed at distance ≤b−2R and no two distinct seeds in B_{b+2R}(x) with radial distances differing by ≤4R. Indeed the nearest then remains strictly closer than any other seed everywhere in B_{2R}(x) by the triangle inequalities (distance change ≤2R for both); it is within b everywhere there. A candidate seed outside B_{b+2R}(x) cannot be within b of a site at distance ≤2R. This is sufficient, not assumed necessary.

Absence of a seed in B_{b−2R} has probability (1−θ)^|B|≤exp(−c θ b⁴)=exp(−cβ⁴) for b≫R. The ball volume is O(b⁴); for any possible first site in the ball, the set of second sites in that ball whose radial d∞ distance is within 4R of its own has cardinality ≤C (R+1)b³. This follows from the difference of integer fourth powers of the outer and inner side lengths (truncating inner radius at zero); b+2R<N/4, no wrap multiplicities. There are at most C(R+1)b⁷ ordered pairs, and every distinct pair is simultaneously seeded with probability θ². Union bound yields
```
  1−p ≤ exp(−cβ⁴) + C β⁸ (R+1)/b = o(1).                    (1)
```
No global probability that all sites are eligible is asserted, nor does its small omitted fraction alone pay a physical a^-2 price. Since the independent seed arrays on B_{b+2R}(x) and B_{b+2R}(y) are disjoint if d∞(x,y)>2(b+2R), their eligibility indicators are independent at those distances. Thus
```
   w(h)=E_seed[m_0 m_h],  w(0)=p,   w(h)=p² for d∞(0,h)>2(b+2R).    (2)
```
This is an exact finite-distance identity, not a decay rate from the gauge theory.

## 3. Remove all local conditional terms AND the inverse-mask modulation

Apply the entire deterministic eligible-mask conditional Ward proof for each seed realization at fixed physical P=μ_rK. For the actual fixed grid formed by its interiors and collar, H_z=E_P[·|S_z,V] depends on the corresponding reads at that geometry; define f^H,D^H,T^H as in the deterministic packet. All means of these centered masked marks vanish for each fixed z (not only after averaging z). The covariance/operator norm estimates and local support hold uniformly for every realization, even rare masks of small density: M_z multiplication is a contraction, H_z projection a contraction, relevant complete reads of one cell confined to distance Cb. Averaging over seed randomness and then over simultaneous fine translations and proper-hypercube rotations preserves each PSD/operator bound, local support and exact algebra. It does not assume that the actual K is fine one-step translation equivariant. Denote the final averaged conditional D covariance by A_D(h). It remains a PSD translation-convolution operator with polyβ unnormalized Fourier sup. In particular it is the covariance of the centered projected D variables on a common physical law with independent sampled separator, with the extra finite index symmetrization. The same weighted identity as before is
```
   w(h) C(h)= (4A²)^(-1) A_D(h)+L̄(h)+sp ,                      (3)
```
where L̄ comprises only the cell-local residual/cross K scores, with support ≤Cb and Fourier sup polyβ. Fine C is invariant; physical marks remain centered per sea mass. No moment or smoothing of physical boundary values under random seed selection has been presumed.

The autocorrelation w now has a stationary random mask rather than a deterministic mask averaged over shifts, so one must **not** assume its normalized zero Fourier coefficient is exactly p² (there can be random empirical-density fluctuations). Instead w−p² is the covariance kernel of the stationary centered real random field m_x−p. It is positive definite with nonnegative normalized Fourier coefficients and total Fourier Wiener norm w(0)−p²=p(1−p). Thus the same inverse series as before gives
```
  ||w^-1||_W≤1/[p(2p−1)],
  ||w^-1−p^-2||_W≤p^-2 ||w^-1||_W p(1−p) .                   (4)
```
Pointwise w≥2p−1. Importantly by (2), g=w^-1−p^-2 is supported on d∞≤2(b+2R). It has bounded Wiener norm, though its arithmetic may vary rapidly across the local support.

Equation (3) divided by w pays L̄ at O_F(a² b⁴ polyβ)+sp using the existing smooth near-cutoff gain and (4). To change the actual *remaining* force covariance from A_D/w to A_D/p², choose the same fixed multiple radial smooth cutoff χ_b equal to one on the support of g, zero outside a fixed multiple of b. The error pairs **the full** A_D covariance (not asserted local) with test ψ̄(ah) χ_b(h) g(h). Its normalized Fourier Wiener norm is ≤C_F (ab)^4 ||g||_W, using the near fourth-order test estimate and the finite Fourier product inequality. Since the unnormalized Fourier eigenvalues of A_D are bounded by polyβ, the physical cost is again O_F(a² b⁴ polyβ). This reasoning does not require differentiating a mask or Fourier regularity of the surviving long-range D. Hence the all-anchor initial physical H3 satisfies
```
  H3 = [4 A² p²]^-1 a^-2 Σ_h A_D(h) ψ̄(ah)
              + O_F(a² b⁴ polyβ+a²β⁸) + sp.                     (5)
```
The same with fine-only collar H_z=E[·|S_z] and T=0. Choose fixed L sufficiently large to pay the attained finite polynomial exponent while b≫R. w and p depend only on geometry, not mass; per-mass direct integrals keep the A=m+4 coefficient inside. This is now an **unweighted original smooth macroscopic angular test** of a true PSD conditional neutral force/quartic covariance, not an inverse-mask aliasing problem; p^-2 is a known constant near one, not silently replaced by one in a potentially divergent pairing. We proved this without comparing conditional projections of separate random grids at the two endpoints. No assertion of a physical band bound for A_D, cutoff-uniform mixing, tuned/graded sources or full D06.

## 4. Conventions and finite checks

The auxiliary independent priority variables simply make an invariant geometrical partition measurable; they never alter the original gauge kernel, mass covariance or signed source denominator. Their use may be replaced by equidistributed random labels in a finite fixture. Fine collar holds the full complement of selected interior link sets, with original U and V, not artificial boundary values. The exact finite check below tests capped labels, eligible-local dependence, separation, probability budgets, and the covariance-derived Wiener inverse; it is not a proof by Monte Carlo and does not mechanize measure disintegration. The analytic and independent combinatorial review is separate.
