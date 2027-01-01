# Counting the centered mass coefficients

## At fixed links

Let $L$ be the list of all spin-pair slots, each present once. Use $A\preceq L$ for an ordered sublist. Put
\[
 X_i=e_i-1,\qquad
 w_U(A)={\rm cofactor}_{D(U)}\!\left(\prod_{i\in A} X_i\right).
\]
The product uses the source orientation and includes the empty product. On a regular field each term is real and nonnegative by [distinct-slot positivity](../target_distinct_pair_contacts_20270101/TargetDistinctPairContacts/Distinct.lean). There is no distinct-site restriction. [Sublists](TargetOccupationCoefficients/Sublists.lean) handles multiplicity and [ordering](TargetOccupationCoefficients/Ordering.lean) permits an arbitrary list without repeats to be read in the fixed order.

Expanding a finite product before taking the cofactor gives
\[
 \sum_{A\preceq L}z^{|A|}\prod_{i\in A}X_i
   =\prod_{i\in L}(1+zX_i)
   =z^{|L|}\prod_{i\in L}(e_i-(1-z^{-1})),\qquad z\ne0.
\]
Each sublist occurs once. For a nonzero real $z$, apply the [row replacement identity](../target_distinct_pair_contacts_20270101/TargetDistinctPairContacts/Square.lean) to this last word. Since all rows are selected, multiplying the switched matrix by $z$ gives $zI+(1-z)D$, exactly the centered mass matrix. There are two components per slot. Its determinant absorbs the factor $z^{2|L|}$. Thus [`uniform_square`](TargetOccupationCoefficients/Uniform.lean) agrees with the square of the oriented massive integral.

For $0<z<1$ the physical orientation is positive and the power sum is nonnegative. This fixes the sign on an infinite set, so [`generating_eq`](TargetOccupationCoefficients/Generating.lean) is an equality of polynomials on the entire complex plane. In particular its constant coefficient can vanish. Evaluation at $z=1$ gives one, because the mass matrix is the identity and the cofactor orientation is normalized there. Thus $\sum_A w_U(A)=1$. For a sublist $H$ the sum over $A\preceq H$ is the vacancy weight of the complement. Its square is the determinant obtained by replacing the rows of $H$ by the identity rows. [`cap`](TargetOccupationCoefficients/Vacancy.lean) bounds each individual weight by one.

## At the original vacuum

Define $d_A(U)$ by multiplying $w_U(A)$ by the exact Wilson weight and dividing by the original integrated vacuum. The Lean definition [`atom`](TargetOccupationCoefficients/Location.lean) uses the original native density. On its support regularity identifies the two expressions. The integrated statement at order $j$ is
\[
 P_j=\sum_{|A|=j}\int d_A(U)\,dU,\qquad
 |P_j|=\int\sum_{|A|=j}|d_A(U)|\,dU .
\]
The first follows by [finite coefficient integration](TargetOccupationCoefficients/Orders.lean) and the second by [positivity](TargetOccupationCoefficients/TotalVariation.lean). The total mass one above concerns the unweighted occupation law at fixed links. Summing the $d_A$ leaves the Wilson weight divided by the original vacuum. It does not give one pointwise.

If the lattice index is divisible by four on the support, the centered polynomial there is even. Every odd coefficient is a sum of nonnegative terms, so [`odd_atom`](TargetOccupationCoefficients/Odd.lean) vanishes separately for each odd list. This survives arbitrary measurable thinning. The general bound without this hypothesis keeps odd coefficients.

For $t\ge0$ and a measurable family with $|v_A(U)|\le t^{|A|}$ almost everywhere,
\[
 \int\left|\sum_A v_A(U)d_A(U)\right|\,dU
 \le\sum_j |P_j|t^j=|P(t)|.
\]
Taking $v_A=t^{|A|}$ realizes equality. The same positive majorant applies to [a restriction to degrees at least $k$](TargetOccupationCoefficients/Filtered.lean). Neither an auxiliary mass in the physical denominator nor an inverse of a fieldwise Pfaffian has entered the proof.

## A common array and two radii

For $0\le t\le R$, $R>0$, the absolute tail from degree $k$ costs at most $(t/R)^k$ times its value at $R$. This follows term by term. Write $q_h$ for the positive local part of $|P_2|$ in a fixed physical window. The [exact remainder](TargetOccupationCoefficients/Excess.lean) is
\[
 E(t)=|P_1|t+(|P_2|-q_h)t^2+\sum_{j\ge3}|P_j|t^j .
\]
Each term is nonnegative. With the support guard the tail starts at degree four and $P_1=0$. The [final theorem](TargetOccupationCoefficients/Final.lean) uses the one- and two-point bounds from the same bare array. The fixed positive period and fixed positive window precede the constant. The constant and eventual cutoff precede the choice of recovering row, $t$, $R$ and any support guard. Consequently the two radii may vary along the array without changing the estimate. This argument leaves the actual large-radius estimate open.
