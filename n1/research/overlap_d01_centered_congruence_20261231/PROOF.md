# Proof of the centered continuation

[Statement](README.md) · [Proof modules](SeaSquare/Result.lean) · [Scope](SOURCES.md)

## 1. A branch in the actual overlap algebra

Fix a history of nonzero gauge weight. Work on one height projection $E=E_c$. Write $z=z_c$. The overlap circle and normality imply

$$
(H+H^*)E=2z^2 E,\qquad HH^* E=z^2 E .
$$

All the operators here commute with $E$. Multiplying the first identity on the left by $H$ and using the second gives $H^2 E=2z^2 HE-z^2E$. Hence

$$
(H+z)^2 E=2z(1+z)HE,\qquad
(H+z)(H+z)^* E=2z^2(1+z)E.
$$

For $c<1$ these are the square and modulus assertions after division. At $c=1$ the original complement kills the entire height, including multiplicities, and our chosen branch is zero. At $c=0$ the same formula gives the identity on the kernel. The spectral projections sum to the identity and are pairwise orthogonal. Each branch preserves every height. This proves $C^2=H$ and $CC^* E_c=z_c E_c$. The latter identity applied to row duals and summed by Parseval proves contraction. In particular there is no loss from a small spectral separation. See [Complement](SeaSquare/Complement.lean), [Numerator](SeaSquare/Numerator.lean), [Branch](SeaSquare/Branch.lean), [Square](SeaSquare/Square.lean) and [Norm](SeaSquare/Norm.lean).

Charge symmetry is a transpose identity. Both $H$ and the native spectral projections satisfy $X^\top J=JX$. Products of commuting such matrices have the same property, as do their scalar multiples and sums. Each branch commutes with $A_m$ at positive mass. Thus the bilinear form on the two transformed rows has matrix

$$
C E_c A_m (-J) E_e^\top C^\top
 =\mathbf 1_{c=e}\,E_c A_m C^2(-J)
 =\mathbf 1_{c=e}\,E_c K_m(-J).
$$

Here $J^2=-1$ converts transpose symmetry into $(-J)X^\top=X(-J)$. The [Lean proof](SeaSquare/Congruence.lean) uses skew interchange of the two arguments. Transforming every row preserves the positions in the ordered update of the last two slots. Induction in [Naturality](SeaSquare/Naturality.lean) and [Lift](SeaSquare/Lift.lean) proves the positive-mass identity and reconstruction.

## 2. Continuation without a quotient

The packet is a polynomial in the mass, since its rows and native projections are fixed and the original occupied field word is polynomial. If no injection of the slots into distinct frame columns of their prescribed heights exists, alternation gives zero identically. Otherwise fix such an injection. Write $r_m(c)=\sqrt{c^2+m^2 z_c^2}$ and let $Q_p(m)$ be the product of $r_m(c_j)^{1/2}$ over the unused columns. Positive orientation gives

$$
p_m=Q_p(m)\prod_i r_m(p_i)^{1/2}.
$$

Multiply each diagonal contraction by $r_m(c)$, using one square root per incident slot. This is exactly the centered turned line of [SeaFour](../overlap_d01_four_measurements_20261231/SeaFour/Turn.lean), after the fixed change of the second argument. It has a continuous extension at zero. Each monomial uses each slot once. Thus $W_p$ equals $Q_p$ times the expansion with the turned lines on the positive interval, and also at zero by continuity. Any unused kernel column makes the endpoint zero. [Spare](SeaSquare/Spare.lean) and [Endpoint](SeaSquare/Endpoint.lean) prove these assertions. The proof uses a positive grid to identify the endpoint and continuity of the actual packet to recover the full path. In particular the proof never inserts the totalized Lean inverse at a singular point into the physical identity.

## 3. Variation at a specified height

For $c>0$ put $a_c(m)=c/r_m(c)$ and $l_c(m)=mz_c/r_m(c)$. At $c=0$ set $(a_c,l_c)=(0,1)$ throughout. On $[0,t]$ both coordinates are nonnegative, $a_c^2+l_c^2=1$, $a_c$ decreases weakly and $l_c$ increases weakly. Define the charge per slot by

$$
w_t(c)=\tfrac12[(l_c(t)-a_c(t))-(l_c(0)-a_c(0))].
$$

It is zero at the kernel. The inequality $a_c(t)+l_c(t)\ge1$ gives $0\le w_t(c)\le l_c(t)\le1$. At $c\ge b>0$ this improves to $w_t(c)\le\min(1,t/b)$. On the unit height the whole centered line vanishes.

The two coefficients of $a_c$ and $l_c$ in the turned line each have norm at most $z_c\|fE_c\|\|gE_c\|$, using the charge partner isometry. The norm of the combined line admits the same bound by the original normal operator calculation. For two ordered masses, use the triangle inequality only on the **increment**. The increment is bounded by the increase of $l_c-a_c$ times that common cost. Telescoping gives variation multiplier $2w_t(c)$ for a diagonal pair. For unequal labels the line vanishes. See [Drift](SeaSquare/Drift.lean) and [Travel](SeaSquare/Travel.lean).

Multipliers add under products by a two-term telescoping identity. For a sum of functions with a common multiplier the individual size budgets add. All branches of a matching recursion have the same total slot charge $\sum_i w_t(p_i)$. The unused product $Q_p$ is nonnegative and nondecreasing, so contributes multiplier one. Returning the radial factors at $t$ to the vacuum, [SlotCost](SeaSquare/SlotCost.lean), [Price](SeaSquare/Price.lean) and [Path](SeaSquare/Path.lean) give the previous positive-mass majorant with variation multiplier

$$
1+\sum_i w_t(p_i).
$$

An odd number of high slots makes that majorant zero. Indeed, multiply each high end by $-1$. Every diagonal product stays unchanged and the full expansion is multiplied by the sign of the high count. Thus on the kept band either the cost vanishes or at least $2s$ slots are high. The resulting multiplier is at most $1+4+2s\min(1,t/b)$. See [Parity](SeaSquare/Parity.lean), [Bound](SeaSquare/Bound.lean) and [Band](SeaSquare/Band.lean).

## 4. Original source, moving denominator and rank

For every tuple, frame synthesis bounds the line price at $t$ by $\omega_c A_c$, where $\omega_c=z_c/r_t(c)$ and $A_c=\sum_i\|F_i E_c\|^2$. This holds after observing all labels. The sum of prices for high pairs is bounded by $D_*/b$. For the two unmarked pairs use

$$
\left(\sum_c\omega_c A_c\right)^2
\le D_*\sum_i\|F_i K_t\|^2.
$$

The [parent counting argument](../overlap_d01_ordered_roster_20261231/PROOF.md) and the singleton receipts give the budget $M$ in [the statement](README.md) with the original vacuum $Z_t$. The [pointwise estimates](SeaSquare/Observation.lean) precede integration. For $Z_m$ use the nonincreasing positive function $Z_0/Z_m$, of size and variation at most one, and account for $Z_t/Z_0$ separately. See [Measured](SeaSquare/Measured.lean).

Finally a nonzero packet requires the transformed projected rows to be linearly independent, by the alternating exterior readout. Since $C$ commutes with every $E_c$, these rows are the images of $f_j E_{p_j}$ under **one** linear map. Independence descends to the preimages. The low rows are in the span of the original projected low frame. Any tuple outside the band has at most $2s-2$ high slots and therefore at least six independent low rows if it contributes. This proves [the rank test](SeaSquare/Span.lean). Under the rank hypothesis a single full-measure set works for every mass. On it the full and restricted sums agree pointwise. The selected integrals therefore agree at each mass and inherit the same path bounds.
