# From the original ordered readings to one pair

## 1. Weights and multiplicity

Use the actual charge-pair basis, with six slots per site. At fixed cutoff the ordered centered mark of a slot \(q\) is \(X_q=\lambda_q-1\), where \(\lambda_q\) is the product of the two Grassmann generators in charge order. The linear functional below is `TargetCenteredSusceptibility.read` with the fitted Wilson factor, opposite seam, the full Gaussian and the original divisor. For an injection \(v\) from the \(j\) positions to slots let
\[
  w(v)=\left\langle X_{v_1}\cdots X_{v_j}\right\rangle_N,\qquad
  W_j=\sum_{v\ \mathrm{injective}} w(v).
\]
The construction of [Weights](TargetThinCollisions/Weights.lean) uses regularity where the Wilson density is nonzero. At all remaining fields the weighted integrand is zero. The distinct-pair inequalities apply directly to this integrand, including at a massless zero. In particular \(w(v)\) is real and nonnegative. Reordering a list of distinct complete spin pairs leaves its weighted integrand unchanged. There is no division by the fieldwise massless integral.

Filter the canonical slot list by the image of \(v\). The result is the unique sublist with this image. Since it has distinct entries, all \(j!\) permutations are different and exhaust its fiber. This includes \(j=0\) with one empty assignment. The ordered and canonical sums therefore satisfy
\[
       W_j=j!\,[t^j]R_N(t).
\]
The proof uses the existing [occupation expansion](../target_thin_orders_20270102/TargetThinOrders/Identity.lean), [representatives](TargetThinCollisions/Representatives.lean), [permutation count](TargetThinCollisions/Factorial.lean) and [tuple sum](TargetThinCollisions/Tuples.lean). If the order exceeds the number of slots, both sides vanish.

## 2. A specified pair

For positions \(i\ne k\) keep precisely the assignments satisfying
\[
 A_{ik}(h)=\{\exists b\in\mathbb Z^4,\
       \|x_{v_i}-x_{v_k}-db\|<h\}.
\]
Write \(P_{ik}\) for the sum over this restriction, \(L_h\) for the sum over the union of all such events. Precomposition by a permutation gives an exact weight-preserving bijection between any two specified pairs, with **all** spectator positions carried along. Let the common value be \(P_{j,h}\). Summing the indicators over \(i<k\) gives
\[
 0\le P_{j,h}\le L_h\le W_j,\qquad
 L_h\le \binom j2 P_{j,h}.
\]
This counts a tuple in \(L_h\) once irrespective of its number of collisions. The right hand bound may overcount. See [exchange](TargetThinCollisions/Exchange.lean), [relabeling](TargetThinCollisions/Marginal.lean), [edge count](TargetThinCollisions/Edges.lean) and [union](TargetThinCollisions/Union.lean).

Fix the tiled partition of the torus from the [bilinear contacts](../target_bilinear_contacts_20270101/TargetBilinearContacts/Tiles.lean) at radius \(h/13\). Let \(M\) be its number of labels. For any \(M+1\) points some product of the partition functions is nonzero, by the partition identity. A clear assignment would inject these points into the \(M\) labels, an impossibility. Equivalently all tile assignments are in the collar. The support estimate then gives a strict hit at radius \(h\). Applying this to the first \(M+1\) positions, even when \(j\) is larger, gives
\[
              W_j=L_h\le\binom{M+1}{2}P_{j,h}\quad(j>M).
\]
No estimates on other orders, the fitted bilinear matrix or separated readings enter this argument. See [Packing](TargetThinCollisions/Packing.lean), [Prefix](TargetThinCollisions/Prefix.lean) and [High](TargetThinCollisions/High.lean).

## 3. A separate argument for small orders

Assume here that the separated words of the given presentation are bounded and the blocks eventually have recovering rows \(u\), so \(\sum_b u_b Z_{bv}=1\) on both bilinear columns. Use the earlier smooth collision mask \(C_{d,\eta}\). Write \(E_\eta\) for the sum of \((1-C_{d,\eta})w\) over injections. The mask equals one on a strict hit at \(\eta\), vanishes in the absence of a strict hit at \(13\eta\) and takes values in \([0,1]\). Thus
\[
           W_j\le L_h+E_{h/13}.
\]
The exterior sum allows **all** slot assignments because the complementary mask is zero on every assignment repeating a slot. This is essential. In the centered algebra \(X_q^2=-1-2X_q\), so simply discarding a repeated slot in an unmasked raw word is invalid.

[Letters](TargetThinCollisions/Letters.lean) sums the six slot choices at each position to the actual neutral insertion, half the sum of the two bilinears. [Sandwich](TargetThinCollisions/Sandwich.lean) and [Spacing](TargetThinCollisions/Spacing.lean) identify \(a^{4j}E_\eta\) exactly with the separated part of the tiled reading. Expand first in the finitely many tile assignments and the two measured columns at each position. Every surviving product has separated support. A common constant \(C\) and cutoff threshold suffice for the resulting fixed finite list. All row weights remain outside the list bound. Consequently for every recovering row at every sufficiently large cutoff,
\[
     j!\,\big|[t^j]R_N(t)\big|
        \le \binom j2 \operatorname{Re} P_{j,h}
              + C\left(a^{-4}\sum_b |u_b/2|\right)^j.
\]
This is [estimate](TargetThinCollisions/Estimate.lean) with [uniformity](TargetThinCollisions/Uniform.lean) in the row and the specified pair. For eventual rows with slow entries the final term is slow for each fixed \(j\). Orders zero and one have no pair event and are treated separately in [Segment](TargetThinCollisions/Segment.lean).

## 4. The quantifiers used by the array theorem

Section 2 by itself and [centered_iff](../target_thin_orders_20270102/TargetThinOrders/Criterion.lean) give [price_criterion](TargetThinCollisions/Hybrid.lean). The coefficients through \(M\) can also be paid from a single bound on all centered lists through length \(2M\). This direction uses only the coefficient-to-list counting bound at each \(j\le M\). In the converse direction the hypothesis at every fixed length includes \(2M\) directly.

Choose one positive radius for each period. Apply the first criterion, then [scalar_array](../target_thin_orders_20270102/TargetThinOrders/Application.lean) on that very array. For each fixed separated word, every sufficiently large fixed projection parameter gives the same eventual boundedness and the same prescribed cutoff limit along the given cofinal subsequence. No uniform bound in the projection parameter is asserted. The proof does not invoke Section 3 to obtain separated boundedness.

The pair restriction above still probes a joint order-\(j\) integral. A second-order estimate on two isolated slots cannot simply be substituted. This packet neither factors the spectator weights nor proves the remaining interacting bounds.
