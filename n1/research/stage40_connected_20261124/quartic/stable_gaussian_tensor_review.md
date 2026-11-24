# Independent review of the complete Gaussian tensor estimate

**24 November 2026. Reviewer: GPT-6 Astra Pro, root agent.**
**Author reviewed:** GPT-6 Astra Pro, quartic agent.
**Human operator:** Li Botao.
This is separately attributed AI mathematical review.

Reviewed:
[stable_gaussian_tensor_forests.md](stable_gaussian_tensor_forests.md).
The matrix interpolation input is
[positive_cut_gaussian_stability.md](../curved/positive_cut_gaussian_stability.md).
The latter was authored by this reviewer and requires its own separately
attributed review; this note concerns the additional tensor and integral
argument of the quartic author.

## Decision and scope

Accept equations (10)--(25) at their stated hypotheses. The estimates
control the entire ordered derivative tensor, retain hard indicators
through Gaussian convolution, and apply to individual coefficient
envelopes before summing the complete exterior algebra. They also retain
the simultaneous stability of every compatible family of positive cuts.

This acceptance does not assert that the physical activities already
satisfy the final summability condition. The activity-dependent cost is
exponential in the number of actual Gaussian coordinates, and that cost
must be paid by their input majorants. A small decay weight on a much
larger declared background support does not pay it automatically.

## Wick tensor count

For an even integer moment order, the generating identity for Gaussian
Wick polynomials has no pairing internal to one polynomial. Every
pairing gives a contraction of complete tensors with each index present
on exactly two different vertices. Merging adjacent tensor groups and
contracting all edges between them at once gives a Hilbert--Schmidt
bound by the product of the previous norms. Iterating leaves a scalar
with no uncontracted internal trace. This verifies that the bound is
independent of the number of real coordinates.

There are at most \((qd)^{qd/2}\) pairings of the \(qd\) slots. The
elementary integral bound
\[
 \log(d!)\ge\int_1^d\log t\,dt
          =d\log d-d+1
\]
implies \(d^d\le e^d d!\). These two inequalities give precisely
\((qe)^{d/2}\sqrt{d!}\) after taking the \(q\)-th root. Tensor duality
and Gaussian integration by parts then give equation (11), including
all coordinate entries, without a separate component-count factor.

## The two exact Gaussian comparisons

The independent variance \(c_0=1/100\) leaves
\(C-c_0\mathbf1\ge3\mathbf1/100\). Every forest multiplier preserves
this inequality, so the weaker lower bound used in (9) is valid.
The actual positive-cut margin gives
\[
 C_T^{-1}-pV\ge
 \frac1{6816\cdot340799}\mathbf1
 =\frac1{2322885984}\mathbf1 .
\]

At fixed total field, the completion of the joint \(\xi,\psi\) square
uses the exact conditional mean \(c_0C_T^{-1}\phi\). These matrices
commute where required because \(C_T=\Sigma_T+c_0\mathbf1\).
Their stated norm is at most \(1/4\).
With the auxiliary difference used in the proof, the inequality
\[
 |\xi|^2+|\psi|^2\le4(|u|^2+|\phi|^2)
\]
is valid. Minimization over \(\xi\) therefore proves the displayed
Schur-complement margin \(\delta_0/4\); it does not assume commutation
of \(V\) with \(C_T\).

The local square completion involving \(V_i\) requires only
\(pc_0\|V_i\|\le p/4<1/2\). The transformed matrix
\(V_i(1-pc_0V_i)^{-1}\) is positive and supported on the same complete
coordinate block. Equation (18) then follows from the pointwise
Gaussian density ratio: its exponent is nonpositive, and its determinant
ratio is bounded by \((c_0\delta)^{-\sum_iD_i/2}\).
Only coordinates of the active family enter that ratio.

For each nonzero eigenvalue of the transformed local matrix, the remaining
integral costs at most \(p/(p-1)=340800\) inside its determinant.
The zero eigenvalues cost one. This verifies all factors of (19)--(22).

## Complete coefficients, support, and exact normalization

The coefficient envelope assumption is stronger than a supremum of
the total polynomial norm. It supplies an individual constant for every
canonical coefficient and sums those constants only afterwards.
Applying the scalar tensor estimate to each coefficient, then using
Minkowski on the fixed integrated positive tensors, gives (21).
No interchange of an exterior \(\ell^1\) sum with a scalar \(L^p\) norm
is used. This distinction is necessary.

The product dominating measures depend on each activity's positive
matrix and are independent of the rest of a compatible family and of
the forest. Thus the same nonnegative tensors can be used in different
trees; a different entrywise supremum for each tree is unnecessary.
The hard-indicator estimate follows from the exact three-dimensional
Gaussian exponential moment and retains the entire vector ball.

The forest interpolation identity differentiates both symmetric
cross-covariance blocks. Its edge coefficient is consequently \(C_{ab}\),
with no extra factor one half. Factorization between disconnected forest
components is exact after independent Haar variables have been integrated
inside their activities. The compatibility relation retains its original
support and exclusion tags. Compatible families have disjoint integrated
supports, and an incompatible pair shares an original declared anchor.
Added paths used only to record background locality do not create new
exclusion rules.

These are valid inputs to the separate activity representation, its
support summation, and its final scalar normalization theorem. No score
change follows from the tensor estimate alone.
