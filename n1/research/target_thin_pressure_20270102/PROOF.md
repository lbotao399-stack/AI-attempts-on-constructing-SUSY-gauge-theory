# A fieldwise minor bound and its use at the original cutoff

## 1. Two row bounds from the same inverse

On one regular field let \(A=CD,\ H=C(1-D),\ T=A+tH,\ R=T^{-1}\), with \(0<t\le1\). The charge conjugation and overlap identities imply that \(A,H,T\) are skew and both \(A+H\) and \(A-H\) are unitary. The massive operator is invertible, even when \(A\) is singular. [Native](TargetThinPressure/Native.lean) obtains these facts from the lattice definitions.

Put \(P=AR,\ Q=HR\). Adding and subtracting the two unitary identities and multiplying by \(R^*,R\) gives
\[
 P^*P+Q^*Q=R^*R,\qquad P^*Q+Q^*P=0.
\]
Since \(P+tQ=1\),
\[
 P^*P+t^2Q^*Q=1,\qquad (tR)^*(tR)+(1-t^2)P^*P=1.
\]
For \(X^*X+uY^*Y=1\), \(u\ge0\), sandwich by \(X,X^*\). The \(ii\) entry gives
\((XX^*)_{ii}^2\le(XX^*)_{ii}\), using just the diagonal summand of \((XX^*)^2\). Every row of each of \(P,tR\) therefore has Euclidean norm at most one.
See [Contraction](TargetThinPressure/Contraction.lean), [Resolvent](TargetThinPressure/Resolvent.lean) and [Gram](TargetThinPressure/Gram.lean).

## 2. Exact constant for every word

Keep \(T,R\) fixed. Allow any skew \(B\) with row norms of \(BR\) at most \(b_i\ge1\). We prove simultaneously for all such \(B,b\) and every ordered list \(L\) of length \(2k\)
\[
 t^k |G(B;L)|\le\Big(\prod_i b_i\Big)^{1/2}|G(T;\varnothing)|. \tag{1}
\]
The invariant is preserved even if a pair already inserted has indices in common with the next pair.

For the empty list, the Pfaffian identity in the original charge orientation gives
\(|G(B;\varnothing)|^2=|\det B|\,|G(C;\varnothing)|^2\), also for singular \(B\). Normalize each row of \(BR\) by its cap. The Gram eigenvalues \(\lambda_i\) then have sum at most the dimension, so their product is at most one by \(\lambda_i\le e^{\lambda_i-1}\). Using \(B=(BR)T\) proves (1). See [Square](TargetThinPressure/Square.lean), [Rows](TargetThinPressure/Rows.lean) and [Empty](TargetThinPressure/Empty.lean).

Let \(E_{ij}(z)\) be the skew edge with entries \(z,-z\), zero for \(i=j\). In the sign convention of this Gaussian,
\[
 G(B+E_{ij}(z);L)-G(B-E_{ij}(z);L)=2z\,G(B;i,j,L).
\]
This follows by multiplying by \(1+z\psi_i\psi_j\) in the exterior algebra. Choose \(|z|=ut\), \(u>0\). The change to \(BR\) costs at most \(u\) in each affected row by the bound on \(tR\). Multiplying the two caps by \(1+u\), once per occurrence, suffices. The square root of their product increases by exactly \(1+u\). The induction hypothesis applied at both signs bounds \(u\,t^{k+1}|G(B;i,j,L)|\) by \(1+u\) times the previous right side. This holds for every \(u>0\), so the common factor can be removed with no loss. This finishes (1). See [Edge](TargetThinPressure/Edge.lean), [TwoRows](TargetThinPressure/TwoRows.lean), [Probe](TargetThinPressure/Probe.lean) and [AllOrders](TargetThinPressure/AllOrders.lean).

Set \(B=A\) and all \(b_i=1\). Odd words vanish by parity. The result holds for arbitrary ordered lists, without dividing by a massless Pfaffian or resolving individual spectral subspaces.

## 3. The common divisor and the centered product

Work on the original links with the Wilson weight \(W\), the opposite fermion seam and zero angle. On \(\{W=0\}\) both densities vanish. On its complement the field is regular. The massive integral divided by the fixed charge integral is real and nonnegative, so the absolute value on the right of (1) can be integrated exactly. Write \(Z_t\) for the integral after that division and \(V\) for the original complex vacuum. Then \(Z_0>0\), \(|V|=Z_0|\mathrm{massIntegral}|\), and the raw absolute integral of any word satisfies
\[
 {\rm variation}(L)\le t^{-\lfloor |L|/2\rfloor}(Z_t/Z_0)|V|.
\]
[Weight](TargetThinPressure/Weight.lean) and [Density](TargetThinPressure/Density.lean) verify the integrability and the pointwise sign. [Ratio](TargetThinPressure/Ratio.lean) cancels the common normalization only after integration.

For a raw prefix and centered suffix apply the [ordered peeling identity](../target_thin_annihilator_20270102/TargetThinAnnihilator/Peeling.lean) in reverse. Keeping the first centered letter as a raw one preserves total length. A contact removes it and a partner from the suffix, hence saves one power of \(t\). In [Restore](TargetThinPressure/Restore.lean) and [Mixed](TargetThinPressure/Mixed.lean) this gives a multiplier \((1+t)^b\), where \(b\) counts the possible partner cuts in the suffix. A sublist cannot increase the budget. For a distinct centered list \(b\le\lfloor |L|/2\rfloor\). A repetition in a fully centered list gives zero directly. The [result](TargetThinPressure/Center.lean) at length at most \(q\) is
\[
 {\rm centeredPrice}(L)\le (1+t^{-1})^{\lfloor q/2\rfloor}(Z_t/Z_0)|V|. \tag{2}
\]

## 4. Use of the small-mass estimate

Write \(K\) for the lattice side in sites and \(d\) for the fixed physical period. The mass from [Positive §1](../overlap_adjoint_20261205/SharpResonance/positive.md#1-the-measure-and-the-extra-pairs) is \(t=(d/K)^2 e^{-\sqrt{x}}\). The empty-output inequality there concerns the same normalized Pfaffian with \(D_t=t+(1-t)D\) and one divisor before the Pfaffian. To invoke it one must identify the physical family, the seam, orientation, cutoff, selected trajectory and retained period in that statement. Its analytic assumptions, including the cited multiscale bounds, stay in force. The Lean input is the eventual upper bound for the scalar ratio along this family.

[Window](TargetThinPressure/Window.lean) and [SameGrid](TargetThinPressure/SameGrid.lean) need only \(x\le C K\) eventually for the inverse radius to be subexponential in \(K\). [Plateau](TargetThinPressure/Plateau.lean) and [Selected](TargetThinPressure/Selected.lean) supply this growth on a geometric plateau with initial side \(K_0\ge1\), factors \(L_i\ge2\), \(K=K_0\prod_{i<j}L_i\), and \(x=x_0+\kappa\sum_{i<j}\log L_i\). In particular one can use the fixed multiplier and the affine inverse coupling of [Interval §1](../overlap_adjoint_20261205/overlap_window_interval_dec28.md), with the index shifted to the fixed plateau start. The family and bound must hold along the chosen sequence. No uniformity as the period changes is inferred.

At fixed \(q\), (2) now gives the absolute-integral input of the separated-word comparison. [Whole](TargetThinPressure/Whole.lean) applies that comparison at every sufficiently large fixed projection radius, for the original field map and fitted observables.

The [directional deletion estimates](../overlap_adjoint_20261205/overlap_physical_current_deletions_dec26.md) and [retained variation estimates](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md) have further tasks involving physical powers, sharp windows and retained outputs. Equation (2) only supplies subexponential costs for fixed-order coordinate words. The [recorded scope limitation](../overlap_adjoint_20261205/SharpResonance/ROOT_SCOPE_HOLD.md) remains.
