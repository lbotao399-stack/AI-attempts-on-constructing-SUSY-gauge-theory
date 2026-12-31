# Native inputs and scope

The source is the [centered congruence](../overlap_d01_centered_congruence_20261231/README.md) at `dfc0b1f6187ccccd1b2f626c612209939e703f8a`, with upstream main `f41a98c9b66c52288402cced784824fa85503a1d`. Its recursive locks pin the original regulator, the mass polynomial and the ordered input bounds. This supplement adds `XuGap.SeaTrim` and uses the complex maximum modulus theorem from the pinned Mathlib.

* The [six-slot application](../native_referee_source_packet152_20261231/U13-actual-minimal-even-six-slot-internal-high-matching-reduction-dec31.md) concerns the two complete old lines and two external slots after the prescribed prior replacement. The [positive endpoint](../overlap_d01_centered_congruence_20261231/SeaSquare/Result.lean) identifies the centered line with its original matrix and charge factors. The new proof controls the entire signed tuple, including the all-low contribution when the residual bound holds. One can isolate any fixed family of tuples with zero multipliers elsewhere.
* The [singleton receipts](../overlap_d01_ordered_roster_20261231/SeaRoster/Singleton.lean) require the specified Weyl rows, integrability and same-history bounds. A new row family still needs its actual physical input. The joint estimate can instead be supplied directly. In either case the history measure, all auxiliary variables, the frame and the integrated divisor are kept together.
* The previous exact low-rank-five criterion remains useful. It counts independent **low slots** in a nonzero tuple when a pair must be high. The degree-four estimate here handles large low rank through its remaining weight. Using a fifth direction can leave a nonzero fifth-degree coefficient in a six-slot word.

## Computing an optimal split in finite dimensions

The following finite-dimensional interpretation explains how to supply the projection in [Projector](SeaTrim/Projector.lean). It is a paper calculation. The Lean theorems work with any qualifying projection.

On the $c$-space form the positive operator $G_c=E_c(\sum_i F_i^*F_i)E_c$. For an orthogonal projection $Q$ commuting with the heights,

$$
T(F(1-Q))=\sum_c w_c\,\operatorname{tr}((1-Q)G_c).
$$

Diagonalize the $G_c$ separately. List the eigenvalues of $w_cG_c$ together, in decreasing order. Taking the first four eigenvectors (or all if fewer) gives a permissible $Q$. Indeed in that basis the diagonal entries of any rank-at-most-four projection are in $[0,1]$ and sum to at most four. The trace retained is maximized by filling the largest entries first. Consequently the minimum residual is the sum after the first four eigenvalues. Replacing $w_c$ by the indicator of $c<b$ gives the minimum unweighted leak. The two choices can differ. A common measurable choice of eigenvectors at ties is unnecessary for the conull witness, provided one supplies an integrable scalar majorant and the requisite measurability of the readings.

For example five equally visible low directions and very many other directions of tiny weight can leave approximately one full direction's cost. Rank alone gives no usable uniform bound in that example. Conversely a large low space can have tiny residual whenever almost all of the measured low area is in four directions.

## Scaling and the open input

At the customary scales $D_*=LaX/\beta$, $P=K\beta/a$, $t=a\rho$ and $b=aB$ with $0<\rho\le B$, the good-set tolerance on the **fraction** of area missed is $\rho/B$. The exceptional energy target has the factor $(\rho/B)^s$. When $M_1\le cP$, the fixed-divisor bound is at most

$$
L_s(\alpha)(2s+3)!!(2^s+c)LKX\left(\frac{LX}{\beta B}\right)^s .
$$

This substitution leaves the original uniformity requirements on $L,K,X,c,B$ and the moving vacuum ratio. In particular the proof does not establish that the interacting measure supplies a small missing area, the stated exception estimate or the required singleton readings. It proves no exchange of limits and gives no independent construction or score change.
