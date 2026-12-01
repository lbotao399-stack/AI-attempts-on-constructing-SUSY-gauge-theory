# Independent review of the fifth-degree fine-gluino remainder

Reviewer: `ym_mechanism`, 2026-11-23.

Reviewed final draft:
[fermion_fifth_remainder.md](fermion_fifth_remainder.md).

Also read the existing `flat_background_block.md`, `fermion_refinement.md`, and `gluino_gauge_response.md`, including their definitions of the covariant average, gap, heat subtraction, and separated responses. No repository files were edited in this review.

## Verdict

**No blocking mathematical gap found in the stated remainder lemma**, subject to its explicit background, gap, small-perturbation, and support hypotheses.

The proof establishes a regularized determinant remainder of operator degree at least five for a gapped fine operator. It does not establish a local counterterm classification, the full renormalization-group induction for the dynamical gauge integral, or the supersymmetric continuum theory. The final draft distinguishes those statements correctly.

## 1. Uniform inverse and global fifth singular-value estimate

The explicit inverse constant follows from the existing small-curvature gap argument, applied also to the adjoint to obtain surjectivity. The estimate

`||(1+nabla* nabla)^(1/2) L^(-1)|| <= E`

uses only the given inverse bound, `||B||<=1`, and the six curvature endomorphisms. There is no assumed gap for the original massless Dirac operator.

On a torus with every period at least one, the diagonal scalar heat bound is uniform in periods. Unitary parallel transport gives the same operator-norm domination for the connection Laplacian; multiplying the fiber trace bound by rank twelve is correct.

The exact five Mellin contributions are

`1`, `8/(3 pi)`, `1/pi`, `2/(3 pi^2)`, `1/(12 pi^2)`.

They sum to `1+11/(3 pi)+3/(4 pi^2)`, as in the draft. The resulting global fifth singular-value sum is extensive in the torus volume. The draft does not mistake it for a local bound.

## 2. Actual variation of the averaging map

The longest radial segment in the four-dimensional cube of side `13/4` has Euclidean length `13/4`. Duhamel's formula between two unitary transports bounds their difference by this length times the supremum norm of the connection difference.

Jensen's inequality with the normalized nonnegative weights gives the stated bound on `B(A+a)-B(A)`. Since both averaging operators are contractions, the difference of their products has norm at most twice this bound. Multiplication by the stabilizer coefficient two produces `13||a||`; the Dirac variation contributes at most `4||a||`. The total coefficient seventeen is valid.

The exact rowwise decomposition retains both varying averages. Every row term has both-argument support in its fixed cube, and the diagonal multiplication term has that support as well. Pulling both the continuum bundle and the site fibers back by the same unitary identification is necessary and is stated.

## 3. The trace series and what is subtracted

For `T=L^(-1) Delta L`, the Schatten Holder estimate gives

`||T^r||_1 <= ||T||_5^5 ||T||^(r-5)` for `r>=5`.

The logarithm coefficient is exactly `1/(2r)` in magnitude: the factor one half is the Majorana factor. Replacing `1/r` by `1/5` and summing the geometric series proves the factor `1/[10(1-||T||)]` in equation (9).

For equation (10), telescope `T^r-S^r`, place `T-S` and four other factors in Schatten class five, and bound the remaining `r-5` factors by the common operator norm. The `r` telescoping terms cancel the logarithm denominator. The coefficient `1/[2(1-q)]` is correct.

The removed terms are the entire first four powers of the operator perturbation. They are not demonstrated to be local gauge-invariant counterterms. Substituting the nonlinear `B(A+a)` makes these powers contain arbitrarily high connection derivatives. The draft expressly retains this distinction and does not equate its operator-order subtraction with removal of only the first four gauge-field vertices.

## 4. The local bound has no hidden global-volume factor

For a cutoff supported on a set of volume at most `s`,

`||chi exp(-t nabla* nabla)||_HS^2`

is bounded by the diagonal heat kernel integrated only over this support. The bound therefore contains `s`, not the torus volume. Interpolating the Hilbert–Schmidt and operator norms gives a fifth singular-value bound. The inverse-square-root heat integral has worst small-time power `t^(-9/10)`, which is integrable. This proves equation (11) with precisely its displayed gamma-function constant.

This localization does not use a global Sobolev embedding constant depending on torus size. It remains valid for supports wrapping across periodic seams.

## 5. Exponential localization and cyclic estimates

The covariant averaging product has propagation distance at most `13/2`, and its scalar absolute-kernel row and column integrals are at most one. The exponential-conjugation estimate therefore holds even though the conjugated operator need not be self-adjoint.

For the chosen rate `lambda=1/(40M)`, the product of the perturbation bound with `M` is at most

`1/40+26/67 = 1107/2680 < 1/2`.

The conjugated inverse has norm at most `2M`. Its Dirac graph-norm estimate is at most `2E`, because its zero-order term has norm at most `2+1/(2M)` and

`1 + [2+1/(2M)] 2M = 2(1+2M)`.

Applying the local fifth singular-value estimate to this inverse gives equation (12). In each cyclic trace, place five localized inverse factors in Schatten class five and all remaining factors in operator norm. This yields equation (13), including overlapping support positions.

The derivative formula is valid at zero affine-source parameters. The final draft explicitly says so, and it inserts the real part when discussing the positive gapped modulus. For separated original-link variations, the existing locality input makes mixed derivatives of the operator and heat counterterms vanish; for nearby nonlinear variations, additional terms remain. The draft correctly states that restriction.

## 6. Rooted sum and the meaning of its locality

After weighting by the minimum-tree length, half the cycle decay remains. A tuple containing a fixed site has at most `r` choices of its marked occurrence, canceling the `r` in the logarithm. Dropping its closing-edge decay leaves `r-1` independently summable edges. The resulting fixed-length bound is

`(K h)^r D^(r-1)/2`.

Summing from `r=5` gives exactly `K^5 D^4 h^5/[2(1-KDh)]`. The lattice sum defining `D` is bounded by four geometric series using the shortest periodic representatives. Its constant is independent of all torus periods.

The set of visited sites is a set of perturbation positions. Its coefficient still depends on the whole fixed base connection through `L^(-1)`. It is therefore not yet a strictly finite-support gauge activity of the type needed by a complete constructive gauge integration. I requested this distinction during review; the final draft now states it explicitly.

## 7. Physical rescaling and the limited scale conclusion

The final draft explicitly uses the physical site inner product with factor `ell^4` and defines `B_ell` by unitary rescaling. Under these conventions the inverse contributes `ell^5` to the fifth singular-value sum and the number of cells is physical volume divided by `ell^4`. The net factor `ell` in equation (16) is correct.

The varying-average estimate remains seventeen times the physical connection-difference norm: path length acquires `ell` and its stabilizer coefficient acquires `ell^(-1)`. The geometric scale sum has multiplier `3/2`, yielding equation (18).

This conclusion requires a common bounded physical perturbation norm. It is not a bound on typical fluctuating gauge fields under the path integral. It also does not identify a sum of these separate gapped-block remainders with the complete effective-action change between gauge spacings. Both limitations are explicit in the final text.

## 8. Executable checks

I independently ran `fermion_fifth_remainder.py`; all exact checks passed. It verifies the Mellin constant, conjugation bound, geometric scale multiplier, fifth/sixth cyclic Majorana derivatives, and a nonlinear varying-average example.

The last check returns fifth coefficient `1043/160` for the actual varying average and `-33/160` when that variation is incorrectly frozen. This is a meaningful check of the distinction used in the proof. The finite matrices verify the algebra and constants; the volume-uniform operator estimates rest on the written argument.

## Remaining construction work

The first four operator degrees require local gauge-covariant renormalization, with nonlinear averaging contributions included. The massless coarse Pfaffian and source coefficients must be controlled in the joint integral. A complete gauge-spacing induction must then establish uniform renormalized correlation bounds and the supersymmetry Ward identities. This review approves the stated remainder lemma only.

## Root review and current main

The coordinating reviewer separately checked the inequalities in Sections 1–6, including the coefficient seventeen in the full averaging-map variation, the local heat-integral exponent, the trace-series stability estimate, and the rooted combinatorial factor. The clarifications recorded above were applied before promotion.

Main advanced during this work to commit 9ffa4f4d5d24ccd74b98c0a4a1f2d5d1b93de62b, adding the exactly massless partition estimate. The coordinating reviewer read that argument and ran its new certificate. Its one-variable interpolation estimate, the exponent sixty from the twelve constant modes, and the radial cube integration do not duplicate the local determinant remainder proved here. The two bounds control different parts of the joint construction.

Baseline verification consisted of all twenty-four calculations in the previous main runner, followed by the new massless-partition certificate from the updated main. All passed. The additional exact scripts in this directory are replayed by its own runner. No full formalization or continuum existence proof is claimed.
