# B08.5: exact star-free disintegration of the original Ward matrix element

Use the original mass D_m=m+(1−m)D, positive Gaussian exp(λᵀCD_mλ/2), support and AP seams of the canonical Ward20 definitions. No mass, coupling, source or clock is changed. This is an exact reduction for transfer of a current estimate, not a signed lower bound on that current.

## A single signed flux accounts for the cutoff

Let ξ be the original sink spin test on time slice t, O=hλ the separated source, and W the full Wilson times smooth collar. Denote L_ξ=−Σ(∂^c_μξ_x)ᵀ C S_μ(x) and B_ξ=Σ ξ_xᵀ C B(x). These agree with the convention g Q_ξ S_total=L_ξ+B_ξ after discrete summation by parts. For a smooth even gauge multiplier k, apply the original odd change to kO rather than O. Since k is gauge-only, the only cutoff term comes from its link derivative. The resulting exact identity is
  <k B_ξ O> = −<k L_ξ O> + g<k Q_ξ O> + (g/Z_m) Σ_i ∫ W (X_i k) P_i ,
  P_i = ∫ dλ exp(λᵀ C D_m λ/2) v_i O .
Here i runs over original link and generator labels, v_i is the full odd coefficient of Q_g (with both endpoints and its original g/2), X_i the corresponding multiplication field, and P_i keeps the order v_i before O.

For clarity the group integration by parts underlying the last term differentiates the smooth product W times the raw Grassmann polynomial. Its five summands are the derivative of k, of all of W (including the collar), of the coefficient v_i, of the source h, and of the full nonlocal D_m in the fermionic exponential. The original Haar divergence Σ_i X_i v_i is zero. Differentiating the exponential gives the original four-row term with X_i(CD_m) inside, which at invertible fields equals the sum of the Pfaffian-density derivative and the inverse response. At singular fields it is simply the ordered raw complementary Pfaffian polynomial. This shows precisely why the force, density and cubic derivatives need not be bounded separately if the signed flux is controlled. No derivative of a different law or discarded boundary occurs. The original separated source has Q_ξ O=0 when its link/clover and fermion stencils are disjoint from the sink at t=N/3.

## Exact conditional identity beyond smooth cutoffs

Write the raw link array as (z,a) where a consists of every link incident to a site in supp ξ and z is the complement. Only X_i on coordinates of a can have nonzero v_i. For EACH fixed z the compact Haar integral in a of the same derivative is zero: W is smooth extended by zero across the collar, and all accompanying finite-dimensional Grassmann coefficients are smooth on a neighborhood of its support. Fermionic integration by parts likewise holds for fixed gauge array.

Therefore, on integrating a with its product Haar but keeping z an actual coordinate, the signed raw conditional density of (B_ξ+L_ξ)O equals g times that of Q_ξ O, as an equality against bare exterior Haar. It follows for every measurable bounded k(z), including hard sets on the exterior and any coarse blocking that reads only z, with no approximation of the cutoff derivative. Wherever the true conditional partition at z is positive, divide the entire equality by that same partition; where it vanishes, retain the unnormalized equality. For the separated source, the conditional defect is exactly minus the original signed current divergence. This permits exterior randomization or selection without differentiating it; it does not supply any conditional current estimate by itself.

A converse for pointwise, all-spin no-flux cutoffs is helpful. At each sink site and direction, independence of the gluino coefficients and the four gamma matrices requires
  (X_out,a + R_in,a) k = 0
for every color generator whenever Q_g k=0 as an odd polynomial for every test spin. The outgoing group field X and incoming field R act on distinct links; their respective Lie brackets have opposite signs. Commuting these sums and using su(2)=[su(2),su(2)] consequently gives X_out,a k=R_in,a k=0 separately. Connectedness of each SU(2) factor gives independence of each incident link. This converse does not exclude accidental vanishing of an integrated flux for one test or one test polarization.

## What a comparison must keep

A link-pinned cutoff constraining the incident star is not generally star-free. In a chart containing only part of star space its measured current cannot be substituted for the full conditional current without controlling the displayed signed flux or the complementary current. Fluxes of a true complete partition of unity sum to zero exactly before taking norms. A gauge-invariant cutoff is not automatically star-free. Conversely, even an exterior fixed to the trivial field can have a flat temporal toron in its full incident fiber, with AP resonance on charged colors; flat exterior alone does not guarantee a uniform inverse estimate. The separate mixing reader is also not settled by this Ward reduction.
