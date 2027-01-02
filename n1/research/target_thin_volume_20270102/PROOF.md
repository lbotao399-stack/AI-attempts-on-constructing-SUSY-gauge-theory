# A volume estimate from weighted block sums and periodic positivity

The references are to [Schedule generation §§5, 6 and 8](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md#L282-L406). The goal here is the implication from an expansion of the original integrals to an OS norm bound. We separate this implication from constructing the expansion. In particular the symbols for the vacuum and for the field mixing matrices play different roles.

## 1. Costs of all slots

Write $k$ for the number of thin labels in each cell, $m$ for the spectator labels per cell and $d(S)$ for the subtraction order of a nonempty subset of the thin labels. The exponent paid by that subset is

$$
 a(S)=d(S)+1-\frac{2|S|-1}{100}-\frac1{200},
 \qquad a(\varnothing)=0.
$$

For full order $w$ write $e=w+1-(4k-1)/200$. The input [ready](TargetThinVolume/Degrees.lean) asks for real numbers $a_j$ with sum $e$ and $\sum_{j\in S}a_j\le a(S)$ for every $S$. This includes the full set. For a singleton of order $w$ take its full charge. For two labels with $d(\mathrm{all})=w$, the two singleton bounds can both hold exactly when $e\le a(\{0\})+a(\{1\})$. Subtract half the excess from each singleton bound to get the allocation. For singleton orders $d(\{i\})=w_i-1$, the hypothesis $w+1\le w_0+w_1$ suffices. For four labels, orders $7/2,5,11/2,6$ at cardinalities $1,2,3,4$ allow $a_j=e/4$ with $w=6$. See [Two](TargetThinVolume/Two.lean) and [Four](TargetThinVolume/Four.lean). Any other table must provide its own allocation.

Take positive radii $\rho,r$ and $R\ge1$. A block pays $\rho^{|S|}R^{a(S)}$ for its thin subset in each cell and a factor $r$ for each spectator. The charge inequality bounds it below by the product of the individual costs. For a nonzero term with block set $T$, assume each cell and slot has exactly one owner in $T$, separately for thin labels and spectators. Interchanging the finite products over owners and slots gives

$$
 \prod_{i\in T} c_i\ \ge\
   (\rho^k R^e r^m)^{|C|}=:D_0^{|C|}.
$$

The same block may own slots in several cells. [Owners](TargetThinVolume/Owners.lean) and [Cover](TargetThinVolume/Cover.lean) count each slot once even then.

## 2. Summation before division

Let $Z_0\ne0$ be the unmarked integral. A [series](TargetThinVolume/Expansion.lean) provides blocks with bounds $\alpha_i\ge0$, finite-set coefficients $z_T$, and convergence of $\sum_{T\subset A}z_T$ to the prescribed numerator $v$ along all finite $A$ ordered by inclusion. Require for each nonzero term the ownership above and

$$
 |z_T|\le |Z_0|\, U^{|C|}\prod_{i\in T}\alpha_i,
 \quad U\ge0,\qquad
 \sum_{i\in A}\alpha_i c_i\le |C| b .
$$

[Rooted](TargetThinVolume/Rooted.lean) proves the last bound from a charge dominating each $\alpha_i c_i$ after summing its roots and costing at most $b$ per root on every finite subfamily. For any such $A$, multiply the triangle inequality by $D_0^{|C|}$ and use the ownership bound. The remaining sum is bounded by

$$
 |Z_0|\,U^{|C|}\prod_{i\in A}(1+\alpha_i c_i)
 \le |Z_0|\,(U e^b)^{|C|}.
$$

Division and passage to the specified limit give $|v/Z_0|\le\kappa^{|C|}$ for $\kappa=U e^b/D_0$. This uses one vacuum factor across the entire term. All signed cancellations needed to obtain the bounds on $z_T$ have to occur in the physical construction of the series.

## 3. Two cells and the order of the limits

The board has side $2H$ with $H>0$ and four coordinates. The [pair](TargetThinVolume/Pair.lean) uses the origin and its neighbor across the fourth wall. They are distinct even for $H=1$. Each is charged $\kappa$. The empty tag has cost one. [Chessboard](TargetThinVolume/Chessboard.lean) applies the [finite board theorem](../target_cell_bounds_20261231/TargetCellBounds/Chessboard.lean) to deduce the bound $\kappa^2$ on the pair from the homogeneous bounds.

Here is why the board hypotheses are appropriate for the particular use in [estimate](TargetThinVolume/Root.lean).

1. At a fixed selected period, [expansion](TargetThinVolume/Expanded.lean) specifies a finite palette and one polynomial $P_a$ in raw labels for every allowed placement $a$. These polynomials are fixed across the cutoff sequence. They must be separated at this period. On the empty board the polynomial is the unit. On each filled board we need the series above on a cofinal set of cutoffs, with its numerator and vacuum fixed to the physical integrals.
2. [Numerator](TargetThinVolume/Numerator.lean) retains both wrapped profiles, the rotated label in the second part, the fourth power of the mesh and the original product order. Each component is integrated with the same $N,\beta,c$ as the vacuum. The latter is nonzero by the positivity conclusion of the imported `Paper.step03`. Finite linearity of the readings after division yields the one-divisor identity. [SumLimit](TargetThinVolume/SumLimit.lean) applies cutoff convergence term by term. In particular a cofinal estimate suffices independently on each filled board.
3. [Positions](TargetThinVolume/Positions.lean) requires the translation identities of the placement values in modulus, preservation of tag type and a realization of the three readings at each wall as the moduli of a cross Gram entry and its two diagonals. [Half](TargetThinVolume/Half.lean) applies periodic positivity to linear combinations of the two coefficient vectors and obtains the square bound. The shift error and the positive part of the square defect thus vanish in the cutoff limit. Finite-cutoff reflection positivity of every marked integrand is unnecessary.
4. At this period the pair modulus must equal the modulus of the full raw Gram sum for the polynomial under test. [Form](TargetThinVolume/Form.lean) uses all ordered cross terms. [Reading](TargetThinVolume/Reading.lean) passes to the period limit along the same $\psi$ where the original disjoined readings match the projected ones. The right inverse, involution relation and forward supports give the disjoined Gram words. The OS norm is at most $\kappa$ by the real-part inequality and the nonnegative square root. Periods admitting placements need only be cofinal. No diagonal exchange of cutoff and period limits occurs.

## 4. Scale and residuals

Take $\rho=1/\mathrm{slow}(F,X_q)$ and $R=M_q/B$ with $B,r>0$ fixed. [Radii](TargetThinVolume/Radii.lean) gives exactly

$$
 \kappa=\frac{U e^b B^e}{r^m}\,
    \mathrm{slow}(kF,X_q) M_q^{-e}.
$$

For $k\le4$ the margin $e-(w+1-8/100)$ is at least $1/200$. Use half that margin for the constant and half for the slow factor under the growth hypothesis of the [comparison package](../target_thin_quotient_20270102/README.md). [Uniform](TargetThinVolume/Uniform.lean) chooses this threshold before the board, vacuum, numerator or expansion. With factor one, [Root](TargetThinVolume/Root.lean) therefore gives the asserted norm bound for every future polynomial having the indicated placements and expansion. The fixed constants may depend on the original finite family. The threshold becomes a new choice if those constants change.

For application to the span argument, [Subwords](TargetThinVolume/Subwords.lean) allows a correction by subwords tested against all forward bras. [Cell](TargetThinVolume/Cell.lean) uses one lower polynomial across the given list of spectators, the corresponding residual bounds and separate null equations. It yields the three comparisons required by the preceding package. This step still needs the actual identities and bounds for those corrections.

## Scope

The estimate does not select a physical trajectory, construct the marked RG expansion, prove the unmarked comparison to the same vacuum, or place the actual reflected operators. Those are inputs. The proof also leaves the tuning, free span and null-operator identification in the generation argument to their own steps. An arbitrary complex series fitted to a scalar with adjustable constants would not supply the required uniform expansion for the selected raw array.
