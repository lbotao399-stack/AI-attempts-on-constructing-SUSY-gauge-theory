# Independent second-eye analytic review of the native fine-factor module

**24 November 2026. Reviewer: positivity/source-construction agent.**

Reviewed [full_native_determinant.md](full_native_determinant.md), together with the pinned native gap/heat prescription, the existing local-sector heat comparison, and [native_source_module.md](native_source_module.md). This review is independent of the determinant author's derivation. It does not establish the external reconstruction theorem afresh or replace its stated hypotheses.

**Verdict:** no blocking analytic gap found at the stated scope. The estimate concerns the entire gapped native determinant and its original-link derivatives in a controlled chart. It does not control the ungapped coarse Pfaffian, the remaining gauge integral, a physical scale iteration, or a continuum limit. No silent replacement of the physical admissibility measure was found.

## 1. Complex chart and sectorial gap

The continued adjoint in `K(z)=L(bar z)^dagger L(z)` is holomorphic. It must not be interpreted as the ordinary positive product at complex `z`; the note distinguishes these correctly. The two bounded perturbations have norm at most `1/(8M)`. Their form cross terms and product give the relative bound

$$
2\frac18+\frac1{64}=\frac{17}{64},
\qquad
\operatorname{Re}\langle u,K(z)u\rangle
\ge\frac{47}{64}\|L_0u\|^2.
$$

The stated uniformly elliptic closed-form realization therefore has a numerical-range gap independent of the number of cells. The real interpolation is allowed to leave the physical domain only inside a reconstruction margin, while its gap is recovered by this bounded perturbation estimate. This does not replace or shrink the integration measure.

The complex-time circle estimate also checks. If `|zeta-t|=t/4`, then `Re zeta>=3t/4` and `|Im zeta|<=t/4`; the imaginary part of the relative form is bounded by `17/64`. Hence

$$
\operatorname{Re}\langle u,\zeta K(z)u\rangle
\ge
\left(\frac34\frac{47}{64}-\frac14\frac{17}{64}\right)
t\|L_0u\|^2
=\frac{31t}{64}\|L_0u\|^2.
$$

Cauchy differentiation of the analytic semigroup therefore gives the asserted graph-power bounds. This uses the sectorial form and not a selfadjoint spectral theorem at complex gauge parameters.

## 2. Why the smoothing comparison costs changed volume, not total volume

Here is an explicit version of the local step which is compressed in the main note. After the stated local bundle identification, two nearby systems differing on `r` original links have coefficient differences supported in a fixed thickening of these links. The thickening is covered by `C r` fixed balls with bounded multiplicity. The second-order principal symbol is unchanged, so the differential part of their operator difference has order at most one. The smoothing differences have both variables in a fixed further thickening.

Let `K_j(u)` be the differential operator plus `u` times its smoothing part, for `0<=u<=1`, and let `R_j` be that smoothing part. For `0<=s<=1`, uniform lower bounds on the real forms give uniformly bounded semigroups. Uniform elliptic graph norms and bounded smoothing kernels give

$$
e^{-sK_j(u)}R_j:L^2\longrightarrow H^m
$$

with bounded operator norm for every required fixed `m`. At a complex parameter this follows by commuting each graph power through the semigroup onto the smooth input `R_j`; every lower graph power is bounded as well. No use of real positivity of the smoothing interpolation is required.

On a common bundle, expand

$$
R_1e^{-tK_1}-R_0e^{-tK_0}
=(R_1-R_0)e^{-tK_1}
 +R_0(e^{-tK_1}-e^{-tK_0}).
$$

The first term has localized smooth output and trace norm `C r`. Apply Duhamel to the second term and cycle its trace so that the localized differential difference is next to `e^(-sK_0)R_0` (or use the adjoint arrangement). That factor has every needed Sobolev order uniformly even at `s=0`; the local differential difference loses at most one order. Localize its output onto the `C r` balls. On each fixed auxiliary four-dimensional torus, the inclusion `H^m -> L^2` is trace class for `m>4`, with a fixed sum of singular values. Adding the local trace norms therefore gives `C r`, independent of total volume. The remaining semigroup has bounded norm for `t<=1`.

The same argument with the common-exterior cutoff is valid if the two local bundle descriptions are kept separate. Cutoff commutators have order at most one and remain in the same fixed thickening. Thus they have exactly the localization and Sobolev properties just used.

It follows that the relative trace of `R e^(-tK(u))` is bounded by `C r` for `t<=1`. Differentiating the heat trace with respect to `u` contributes its explicit factor `-t`. Integrating in `u` therefore changes the relative short-time remainder by at most `C r t`, and introduces none of the three divergent heat coefficients. This is the required estimate; an extensive `C V` bound is not substituted anywhere.

## 3. Differential heat comparison and long times

For the differential parts, the finite-order Gaussian heat-parametrix construction uses bounds on complex lower-order coefficients and finitely many of their spatial derivatives. The scalar positive principal symbol is unchanged. Such estimates apply equally to complex lower coefficients within the uniform chart; no complex Brownian parallel-transport formula is needed.

Inside the changed thickening, the subtracted diagonal remainder is `C t` per unit volume. Outside a further fixed thickening, the local heat coefficients agree. Duhamel and Gaussian off-diagonal bounds give an exponential in squared distance divided by `t`. Integrating distance shells costs `C r t` on `0<t<=1`: the fixed positive exterior distance makes the exponential absorb every displayed negative power of `t`. The shell counting on periodic lattices is bounded by the corresponding covering-space estimate and does not depend on the periods.

For `t>=1`, at least one heat factor in a Duhamel integrand has time at least `t/2`. The sectorial graph-power estimate supplies arbitrary fixed local Sobolev smoothing on that factor, with exponential decay. The shorter factor has the uniform semigroup decay from the gap. Put the localized first-order difference, or its adjoint, on the long factor. The same trace-class inclusion costs `C r`; integrating the time variable gives the stated `C r(1+t)` prefactor. The derivation remains valid for the continued adjoint semigroups.

These arguments justify holomorphy and the volume-independent relative heat bounds under the listed coefficient, kernel, and gap inputs. The absolute heat trace is still extensive; the proof does not claim otherwise.

## 4. Cutoff removal and tree norms

Integrating the relative `C r t` remainder over omitted proper times `0<t<h^2` gives `A r h^2/4`. In `n` separate complex parameter variables, each of radius `rho/n`, mixed Cauchy differentiation gives the coefficientwise bound

$$
\frac{An}{4}\left(\frac n\rho\right)^n h^2.
$$

Repeated occurrences of one link are separate parameter directions. Ordinary commuting chart derivatives, rather than ordered left-invariant derivatives, are required and are explicitly used. This is a bound for each differentiated coefficient; the note correctly avoids claiming the same rate in the fully summed spatial norm.

The separated second response is trace class because both off-diagonal inverse pieces are Hilbert--Schmidt on fixed four-dimensional supports. Cauchy differentiation of this holomorphic response controls every further fixed order. A farthest-pair distance is at least the minimum connecting tree length divided by `n-1`; the resulting exponent and the near-pair compensation in the stated constants are correct.

The rooted sum uses `exp(-nu min_tree length)<=sum_trees exp(-nu tree length)`, followed by leaf summation. The half-integer midpoint lattice bound uses `|x|_2>=|x|_1/2` in four dimensions. The count `n^(n-2)` remains valid for labelled derivatives even when positions coincide. The fifth-order Taylor remainder and its sixth-derivative variation retain all nonlinear averaging-map and curvature-subtraction contributions. The factor is exactly `1/120`.

## 5. Check of the companion source counts

The source module's Pfaffian estimate follows from exterior powers on the full spinor Hilbert space. If the test spinors are the columns of a map, the determinant of their bilinear covariance matrix is bounded by `M^(2n)` times their Hermitian Gram determinant. Taking the modulus of `Pf^2=det` yields the stated `M^n sqrt(det Gram)` bound, including linearly dependent tests. There is no omitted Wick-pairing factorial.

Summing over even source subsets is bounded by the elementary symmetric polynomials, and then by the hyperbolic cosine of the weighted total test-spinor norm. This controls arbitrary source count only when that displayed weighted norm is bounded; an extensive source is not incorrectly assigned a volume-independent norm.

The ordered derivative-partition formula follows exactly from the product rule and `partial G=-G(partial L)G`. For `k` internal inverse-derivative blocks, there are at most `(k+2)^r` assignments of the labelled derivative positions. Choosing one link anchor per nonempty internal block leaves `r-k` bounded-neighborhood choices. The `k+1` inverse links form the summed path between the two endpoints. Attaching remaining derivative positions costs at most `2Rr`, giving the stated exponential factor. The source-density assumption for any additional family of endpoints is explicit and necessary.

The zero-derivative identity term in the full coarse kernel is included. All coarse Grassmann variables remain unevaluated; no inverse of the massless coarse operator is used. These are bounds on the conditional fine-integration output, not on the final normalized joint gauge/coarse expectations.

## 6. Limits of this independent review

The external local reconstruction, its fixed spectral margin, and the original native gap remain inputs. Their claimed elementary consequences—uniform local link analyticity, finite range, and bounded overlap—are compatible with the fixed-path and local-matrix construction described in the pinned sources. This review does not certify a new external theorem for those inputs.

The finite algebraic verifier can test nonlinear Taylor bookkeeping, Pfaffian identities, and numerical rational constants. It cannot establish the complex relative heat theorem or any continuum convergence. The present review supplies a separate analytic check of those arguments at their explicitly stated finite-scale scope.
