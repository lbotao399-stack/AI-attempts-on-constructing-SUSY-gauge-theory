# Actual fitted-regulator interpolation: relevant retuning as one connected source

The finite normalized comparison formula in packet 113 applies to any two finite weights on the same rooted hierarchy. The missing step is not a comparison of pointwise plaquette weights by themselves: the relevant physical coordinates have to be kept fixed while the action changes. The following finite response identity uses the actual fitted-coupling shooting equations of the original Step 13, rather than introducing a separate mass fit for each marked word.

For a finite depth, write the inverse-coupling coordinates as B=(β_s)_{s=0}^N, with the same prescribed terminal physical inverse coupling x and reference centers c_s. Let a real interpolation parameter u vary only the chosen regulator. In the actual prepared return define the increment error D_j(B,u) with the scalar and wave readings prescribed exactly as in the original fitting. Thus

\[
\Phi_s(B,u)=c_s+\delta+\sum_{j<s}D_j(B,u),\qquad B(u)=\Phi(B(u),u).
\]

Assume on one common closed trial box, for the full interval of u, that (i) the map preserves the box and contracts its sup norm by λ≤1/400, (ii) its real derivatives are continuous on a neighbourhood of this box, with the same contraction derivative bound, (iii) no new gauge or mass field coordinate is selected when u changes. These are properties to check on the actual perturbed return; they are not consequences of small pointwise changes of the microscopic cutoff. For an additional tuned relevant block the same statement holds in the common weighted norm if that block is also a contraction; alternatively invert its actual coupled Jacobian. The exact massless symmetry may fix its bare mass without a retuning derivative.

**Finite fit response.** The unique fixed-point curve is differentiable in the interior, and

\[
B'=\sum_{k\ge0}(D_B\Phi)^k\partial_u\Phi,
\qquad\|B'\|_\infty\le\frac{400}{399}
\sup_s\left|\sum_{j<s}\partial_uD_j\right|.
\]

Proof: the contraction implies continuity uniformly in the finite depth. Subtract the fixed-point equations at u+h and u, use the derivative expansion and invert 1−D_B Phi via the norm-convergent Neumann series. The derivative remainder is o(h), because contraction first bounds B(u+h)−B(u)=O(h). This proves the formula and its uniform prefactor. In particular the direction is a single same-trajectory derivative independent of any external marked probes.

Now for a fixed field word F, write N_u(F) for the actual undivided finite Berezin reading with all fit coordinates B(u) and renormalized field coefficients supplied by this same fit; D_u=N_u(1). Differentiate the full product before any local diagonal restriction. In addition to the microscopic regulator mark, this gives the coupling, wave, mass (if present), scalar extraction and field-coefficient derivative insertions of that one fitted trajectory. Let J_u(F) be the sum of these differentiated readings, including the derivative of F's physical coordinates where required. Then exactly

\[
\frac{d}{du}\frac{N_u(F)}{D_u}
=\frac{J_u(F)-\omega_u(F)J_u(1)}{D_u}.
\]

The pure scalar extraction multiplies every word by the same factor, so its derivative cancels in the connected difference. It cannot be dropped at the level of unnormalized absolute bounds. A positive denominator is needed on the real interpolating path; no division by a cutoff value is made.

**Actual multiscale entry criterion.** To use this identity at fixed physical period one must supply the single complete marked coefficient array of J_u in the original rooted norm, subtract the actual relevant readings according to the derivative response B′ and the corresponding physical field/wave coordinate derivatives, and carry the remaining zero-read array through the same selected source return with the actual occurrence/owner counting. A bound on the integrated normalized connected source, not a bound on the undivided global product alone, yields equality of the two limiting field families. The fixed-order real-jet Gevrey cutoff polynomial plus its exact real remainder is a candidate for the bare regulator insertion: the superpolynomial weak-chart derivative size and same-support hard-owner reserve do not by themselves supply the full marked retuned return. A variable support boundary also demands the appropriate regularized boundary insertion. This note leaves these actual source estimates explicit; no regulator equivalence or score increase is asserted.
