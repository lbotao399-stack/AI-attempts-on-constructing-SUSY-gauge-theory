# The error measurement on the original polynomials

Use [Schedule generation §1 and §8](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md) with the [previous normalization of the error](../target_generation_words_20270102/TargetGenerationWords/Error.lean). All comparisons below use the same selected period and cutoff subsequences. The inner limit is the cutoff limit.

## Finite identities

For a bare word $u$ form $u^\natural$ by applying the actual polynomial involution and the time reflection of the test to each slot and reversing the list. Write $B_{mn}$ for the original normalized `bareValue` with the fitted mixture. For $z=((d_i,w_i))_i$ take

$$
 P_{mn}(z)=\Re\sum_{i,j}\overline{d_i}d_j B_{mn}(w_j\, w_i^\natural).
$$

Here juxtaposition denotes concatenation, and coefficients of the approximant are already negated in the error list. The [pair identity](TargetGenerationPolynomials/Native.lean) follows from the adjoint relation of the same bare injection. The integration order agrees with the raw reading. Reindex the sum twice using the unchanged list length. Applying the raw polynomial equality at every term gives [full](TargetGenerationPolynomials/Matrices.lean). The empty path commutes with reflection and realizes the same mixture on the grid. This gives the second exact matrix equality. These comparisons apply even when the chosen polynomial occurs several times.

For any fixed label map preserving the error evaluations and linear on lower spans, push the entire exterior list and the entire lower list forward. In the reverse direction, lift the high label, each exterior word and each lower label in the indicated subspaces. Tests, lengths and supports are unchanged. [transport](TargetGenerationPolynomials/Transfer.lean) therefore preserves the common estimate in both directions, with no injectivity condition.

## Replacing a projected actual target by its reference

Write $K(u,v)=W'(\Theta_+u\,v)$ for the correctly oriented Gram entry on positive-time words. By [the cyclic identity](../target_generation_words_20270102/TargetGenerationWords/Future.lean) this is $W'(v\,\mathrm{rf}(u))$. Thus all labels in $v$ are unreflected. Each can be replaced modulo $I$, the subspace of vectors invisible in every separated insertion. Indeed disjointness of the joined word depends only on its tests, so one may move through the list with a growing fixed prefix. This is [change_middle](TargetGenerationPolynomials/Insert.lean).

For the other argument use the two-word positivity test. Evaluating reality at coefficient pairs $(1,1),(1,-1),(1,i),(1,-i)$ and subtracting within each pair cancels both diagonal terms. The two resulting real equations give [Hermitian symmetry](TargetGenerationPolynomials/Symmetry.lean). Interchange the arguments, replace the second argument as above, and conjugate back. This proves [two_sides](TargetGenerationPolynomials/TwoSides.lean). It avoids any hypothesis that a choice of representatives commutes with the involution.

Extend the limiting real Gram form by zero on combinations containing a word outside the future region. Pushing labels preserves that region. The preceding argument shows that the form factors through any linear map with kernel contained in $I$. To see this on all lists, choose a right inverse on the image and assign arbitrary values elsewhere. Apply the choice after the linear map. The resulting list has the same real form by [push_value](TargetGenerationPolynomials/FutureForm.lean). Only the linear map is used in transporting the lower span. Apply the nested test to the constant limit array and take the nonnegative square root. [factor](TargetGenerationPolynomials/Factor.lean) shows that equality of the graded images suffices.

For the quotient by $I$, [the actual reference identity](../target_generation_seeds_20270102/TargetGenerationSeeds/Centered.lean) identifies each of the twenty-six centers with its bare reference evaluated at the empty path. All other offered rows agree literally. Hence the two families have the same graded images. [polynomial_iff](TargetGenerationPolynomials/Equivalence.lean) uses this fact in the limit and the exact finite polynomial identity on the bare side. This does not assert that a bare reference equals its target at nonzero spacing.

## One scalar sum

Fix a finite list $L$ of spectators and a common approximant $E$ of at most four lower fields in each summand. For each $u\in L$ let $z_u$ denote the full error combination including that spectator. Test just

$$
 \forall\eta>0,\ \exists^\infty m\ \exists^\infty n,\qquad
 \sum_{u\in L}P_{\psi(m),\phi(n)}(z_u)
      \le (C R_q^{-4/5})^2+\eta .
$$

The frequencies mean arbitrarily late indices in the indicated order. For each $u$, the pair supports are separated on sufficiently large periods. The common limits of the polynomial forms exist by the raw word limits and are nonnegative by forward positivity, proved in [finite_limit](TargetGenerationPolynomials/Positive.lean). Finite addition preserves both limits. Thus the displayed condition is exactly an upper bound on the sum of the **limit** readings. Every one is at most that sum. Conversely a common bound $B$ on the limit readings gives $|L|B$ on the sum. The common constant for the norms is multiplied by $\sqrt{|L|}$, independent of $q$ and the spacings.

The [proof of equivalence](TargetGenerationPolynomials/OneSum.lean) includes the empty list. The selection of $E$ precedes the frequencies and the tolerance. No cancellation or positivity at finite spacing is used to infer separate bounds. Finally [on_array](TargetGenerationPolynomials/Root.lean) uses the previously proved span and rank estimates with the original low subspace. The separate physical assumptions for the momentum and current tests are unchanged.
