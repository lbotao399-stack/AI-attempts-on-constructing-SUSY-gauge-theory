# Ordering, locality and summation of connected readings

The input and output belong to a single sector. Constants may depend on the sector. No integral of the constants over sectors is used.

## 1. The finite logarithm

Give the finite ordered set $J$ of **occurrences** a parity function $p$. Repeated labels and repeated test functions have distinct positions. For disjoint subsets $U,V$, put
\[
 \sigma(U,V)=(-1)^{\#\{(i,j)\in U\times V:i>j,\ p_i=p_j=1\}}.
\]
Use ordered subwords throughout. In [the convolution](TargetGradedClusters/Convolution.lean)
\[
 (F*G)(S)=\sum_{U\subseteq S}\sigma(U,S\setminus U)F(U)G(S\setminus U)
\]
both parenthesizations of a triple product sum over the same ordered disjoint triples with sign $\sigma(U,V)\sigma(U,H)\sigma(V,H)$. Exchanging the two factors is legitimate when both tables vanish on odd subsets. The unit is concentrated at the empty set. If $X(\varnothing)=0$, then $X^{*k}$ vanishes below cardinality $k$. This uses the empty coefficient even when the table has many zero entries.

For an even normalized table $F=1+X$ define $C(F)$ by the finite series for $\log(1+X)$ through degree $|J|$. Multiplication by cardinality $D$ is a derivation. [`euler_partial`](TargetGradedClusters/Logarithm.lean) proves
\[
 F*D C_k(F)=DF-(-1)^k X^{*k}*DF.
\]
At $k=|J|$ the last term vanishes since $DF(\varnothing)=0$. Apply this identity to $F$, $G$ and $F*G$. Cancel the normalized table $F*G$ and use that the three logarithms vanish at the empty set. This proves [`add_log`](TargetGradedClusters/Even.lean) without an infinite series or a choice of branch.

For a cut $A$ form
\[
 P_A(F)(S)=\sigma(S\cap A,S\setminus A)F(S\cap A)F(S\setminus A).
\]
It is the convolution of the restrictions to $A$ and its complement, extended by zero outside their respective subsets. A logarithm of either restriction has the same support property. Thus [`mixed_zero`](TargetGradedClusters/Factor.lean) gives $C(P_A(F))(S)=0$ for every $S$ meeting both sides. This argument keeps the sign even when the two factors themselves vanish.

## 2. The same cut applies to every crossing sublist

Let $w_i\ge0$ be upper bounds for the per-slot seminorms through order $m$. Write $w(S)=\prod_{i\in S}w_i$. The bound $|F(S)|\le K w(S)$ is used in this form, including $w_i=0$. Each convolution needs at most $2^{|J|}$ summands and splits the weight exactly. Telescope differences of powers in the finite logarithm. If $|(F-P_A(F))(S)|\le H w(S)$ on all subsets, then [`perturb`](TargetGradedClusters/Lipschitz.lean) gives
\[
 |C(F)(S)|\le {\tt constantLog}(J,K)\,H w(S)
\]
on crossing subsets. There is no division by an individual slot norm.

Take the normalized table of subword readings. For diameter $R\ge D_0\ge1$ the enclosing-test theorem chooses the coordinate cut at gap $g=R/{\tt aspect}(J)$ before seeing the subword data. [`Readings`](TargetGradedClusters/Sector.lean) requires that each crossing subword start at its given value and have the signed limit $P_A(F)(S)$ under the specified translation. Its enclosing-test input is at most $L w(S)/(g+s)^{5+M}$ at displacement $s$. The geometric estimate and integration give $H=BL/(M g^M)$. Noncrossing subsets agree exactly by normalization. For $R<D_0$, the ordinary table estimate suffices. This accounts for the two entries in the maximum defining [`prefactor`](TargetGradedClusters/Diameter.lean). In particular the proof works when the small-diameter case is the only case, as for one slot.

## 3. Passing from products to joint tests

On one open unit chart, take a positive margin $\delta$ between the test support and its faces. Use the [Step 16 Fourier reconstruction](../overlap_step16_lean_20261230/joint/TorusReconstruction.lean) with a smooth cutoff equal to one across this margin. The partial sums share a compact support. Uniform convergence at every derivative order therefore gives convergence in Schwartz space by [`joint_series`](TargetGradedClusters/Reconstruct.lean). Continuity of the **given** joint functional now suffices to evaluate the series. No uniform operator norm for the family of joint functionals is assumed in this step.

For $N=n+1$ slots, each mode is a product of $N$ four-dimensional functions. At integer frequency $\nu$, [the product weights](TargetGradedClusters/Profiles.lean) cost at most a fixed multiple of $(1+|\nu|_\infty)^{Nm}$. The coefficient estimate and summation in dimension $4N$ charge the joint supremum and derivative order $Nm+4N+2$. [`transfer`](TargetGradedClusters/ProductTransfer.lean) applies agreement on products to these modes. It keeps the multiplier $(1+R)^M$ outside the reconstruction cost, giving [`rapid`](TargetGradedClusters/Rapid.lean).

## 4. Relative boxes

Place the first center at $o$ and the remaining centers at the prescribed translations of $o$ indexed by $z\in\mathbb Z^{4n}$. The actual diameter is at least $|z|_\infty$. If $M>4n+k$, the weighted relative-box bound after the previous step is at most a constant times $(1+|z|_\infty)^{-(4n+1)}$. [Dyadic counting](TargetGradedClusters/Shell.lean) bounds its sum by $2\cdot4^{4n}$. [`all_box_moments`](TargetGradedClusters/Final.lean) retains the joint seminorm bound and the same fixed constants for all $z$. Varying the individual tests across boxes costs nothing further under those bounds. This is a statement in the relative variables with the overall center fixed.
