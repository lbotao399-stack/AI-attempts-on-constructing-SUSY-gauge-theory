# From separated lattice measurements to the target labels

Assume the data in [BareLabels](../target_reconstruction_20261230/TargetReconstruction/Statements/BareLabels.lean) and fix a realization $X,\iota$ of `IsBare`. We use precisely the equations of [LimitData](../target_reconstruction_20261230/TargetReconstruction/Statements/OpenInputs.lean). In particular a test of the label action uses the same `Ops` as the variation and short-distance identities. This matters even if the bare equations hold exactly.

## 1. Time factors and 26 equations

Write $b=X.b$. Its kernel consists of coefficients with zero bilinear part and symmetric strength part, by `IsBare.direct`. For each $\rho<\sigma$ keep the difference $u_{\rho\sigma\alpha}-u_{\sigma\rho\alpha}$, and keep both bilinears. Extending these coefficients by zero outside the oriented set changes $u$ by an element of the kernel. An oriented vector in the kernel is zero. This proves linear independence and spanning, hence dimension $2+6\cdot4=26$ for the image of $b$. See [Basis](TargetLabelMotion/Basis.lean) and [Rank](TargetLabelMotion/Rank.lean).

Let $T$ be multiplication by the time factors on the coefficients. They are nonzero and equal on the two orders of a strength. Thus $T$ preserves this kernel in both directions. For a linear quotient $\pi$ the only possible map in the timed equation is
$$
                    j=\pi b T^{-1}.
$$
It kills the symmetric coefficients, including diagonal strengths. This direction uses no injectivity of $\pi$. Conversely its faithfulness in the required sense is precisely injectivity of $\pi$ on the above 26-dimensional image.

Assume that $\pi$ intertwines turns and the adjoint. Each element of the bare action is a turn or a turn followed by the adjoint, so $\ker\pi$ is invariant. The already proved `labelsAgree` identities transport the turns and the adjoint to the timed coefficients. The shear $U(z)=\left(\begin{smallmatrix}1&z\\0&1\end{smallmatrix}\right)$ gives the remaining test
$$
    \pi b T^{-1}\mathrm{covariance}(U(1),l)
       =o.\mathrm{rot}(U(1),U(1))\,\pi bT^{-1}e_l.
$$
Here $l$ ranges over the oriented set. In the covariance formula, swapping the input strength indices changes the two coefficient rows into negatives of each other modulo symmetric coefficients. At equality the row maps to its own negative and vanishes. This recovers the test on all unit vectors. Linearity and the target formula give intertwining at the indicated group element. See [Components](TargetLabelMotion/Components.lean) and [Criterion](TargetLabelMotion/Criterion.lean).

For any coefficient vector and any algebraic linear functional on the quotient, the two resulting scalar functions of $z$ are polynomials by `Ops.polynomial`. The natural powers of $U(1)$ give equality at every natural number. Polynomial identity and separation by the algebraic dual give equality for every complex $z$, with no finite-dimensionality condition on the quotient. Conjugation by $(\mathrm{diag}(i,-i),1)$, a verified right angle, gives $(U(-z),U(z))$ as well. Products at half the sum and half the difference give independent parameters. Another verified right angle, $(J,J)$ with $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$, gives the lower shears. Transvection induction in each factor proves full intertwining. The converse specializes the required law to $U(1)$. The proof is in [Line](TargetLabelMotion/Line.lean), [Angles](TargetLabelMotion/Angles.lean), [Generate](TargetLabelMotion/Generate.lean) and [Choice](TargetLabelMotion/Choice.lean).

## 2. The order of limits and a finite determinant

Fix a cutoff subsequence $\phi$, a period subsequence $\psi$, and limits $S,W$ as in `OneArray.energy`. Let $r$ consist of a test profile and two ordered lists of spectators. Demand disjoint support for the word formed by inserting one label at that position. Write $L_r(v)=W(r[v])$.

At a finite lattice the insertion is complex linear. [Smearing](TargetLabelMotion/Smearing.lean) retains the seam terms, and [Slot](TargetLabelMotion/Slot.lean) retains the order on both sides. Eventual separation for these finitely many compact supports allows the cutoff limit for each sufficiently large period. For a neighborhood of the final value, first take an open neighborhood inside it and use the period limit to enter this open set. At each such period, the cutoff limit then enters the same set. This is convergence along `atTop.curry atTop`, with period on the outside. Its nontriviality and uniqueness of limits give linearity of $L_r$. See [Separation](TargetLabelMotion/Separation.lean) and [TwoLimits](TargetLabelMotion/TwoLimits.lean).

Consider the rows $v_r=(L_r(b e_l))_l$. Every nonzero oriented vector detected by some $r$ means that the common annihilator of these rows is zero. Pick a basis from the family of rows. Its cardinality is at most 26 by independence. Pairing against this basis is injective, so its cardinality is at least 26. Thus one can choose 26 distinct fixed rows with nonzero determinant. The converse follows by matrix injectivity. See [Select](TargetLabelMotion/Select.lean) and [Detect](TargetLabelMotion/Detect.lean).

Under `NullReference` the separated limiting values are unchanged when $b u$ is replaced by $\iota(\mathrm{ref}\ u)$. Use this at one occurrence at a time, with the remaining labels unchanged. The decomposition of a raw label into a target term and a polynomial then replaces arbitrary spectators by polynomials. The equalities involving the reference hold at the limit. The equality between the array value at embedded polynomials and the explicit `bareValue` holds already at the finite cutoff. See [Null](TargetLabelMotion/Null.lean) and [BarePanel](TargetLabelMotion/BarePanel.lean).

For a fixed tuple $q$ of bare rows, denote its finite determinant by $D(i,n)$, evaluated at $\psi(i),\phi(n)$. The entries and hence the determinant converge in the order just proved. A nonzero limiting determinant is equivalent to
$$
  \exists \epsilon>0\quad
  \forall i_0\ \exists i\ge i_0\quad
  \forall n_0\ \exists n\ge n_0,\qquad |D(i,n)|\ge\epsilon .
$$
In one direction take half the limiting modulus. In the other, a zero limit puts the modulus strictly below $\epsilon$ for all sufficiently late cutoffs at all sufficiently late periods. A diagonal sequence or a new tuple at each cutoff would not justify this inference. See [Minor](TargetLabelMotion/Minor.lean) and [BareTest](TargetLabelMotion/BareTest.lean).

## 3. What the measured quotient supplies

Map $v$ to the profile $(L_r(v))_r$ and use the span of profiles as codomain. Linearity proves surjectivity. The reference identity gives surjectivity already on embedded bare labels. A linear section $s$ with values in bare labels therefore exists. Evaluate words by pulling each profile back along $\iota s$. One-by-one replacement proves agreement with $W$ for disjoint words and independence of the section there. This statement gives no rule for coincident contacts. See [Observed](TargetLabelMotion/Observed.lean), [Quotient](TargetLabelMotion/Quotient.lean) and [Measured](TargetLabelMotion/Measured.lean).

For this quotient faithfulness is exactly detection and hence exactly the bare test. For any quotient realizing the separated words, a target mapped to zero gives the same words as an inserted zero, and those readings vanish by linearity. Detection is therefore sufficient for that quotient. A general quotient can retain extra vectors invisible to the measurements.

Equivariance of the reference and the measured replacement allow one to check right angles only on bare representatives, and the shear on the 26 untimed references. The adjoint hypothesis still acts on all labels. [Supply](TargetLabelMotion/Supply.lean) constructs the original `LimitData X W` from these hypotheses, the panel, a section and the displayed remaining laws. In particular, all laws involving the pulled-back word values use that same section.

## 4. Application before energy selection

Use the sign field of `P.Estimates` with the original `Seen` data, the same bound for $H$, and the supplied cutoff limits for the energy. This yields $e_i\ge-\epsilon$ eventually for every positive $\epsilon$. For each eligible period subsequence a finite upper bound attained cofinally now gives a convergent further subsequence by compactness of a fixed interval. Its limit is nonnegative. If it is also nonpositive it is zero. Thin the period subsequence, keep the same cutoff subsequence and $S,W$, and use the zero-limit input on this eligible pair. Conversely, a finite convergent thinning gives a cofinal upper bound, and when the initial sequence tends to zero every thinning has limit zero. This proves the equivalence [scheduled](TargetLabelMotion/Physical.lean).

[Selected](TargetLabelMotion/Selected.lean) uses this equivalence and the measured construction on the zero branch. It asks for the remaining data for every section meeting the right inverse equation, so that it applies to the section just constructed. A particular choice with the same laws suffices for the direct constructor [from_measurements](TargetLabelMotion/Supply.lean). No part of this argument selects a physical schedule or proves the cofinal energy bound. It precedes any application of the one-list root.
