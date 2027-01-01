# Bare labels, the AP difference and the limiting equations

Fix a period row $m$ and cutoff column $n$. Write $r=N_{mn}/(2p_m)$. The construction of the labels themselves will not involve $r$. A bare label is the original function of links with values in the gluino algebra, generated algebraically by matrix entries and gluinos. We work in this algebra, before folding any link or field index onto the finite torus.

## A linear copy of every ordered derivative

Write a finite signed word as $w$ and the unit vector of a signed letter as $e_a$. Set

$$t(\varnothing)=0,\qquad t(aw)=e_a+3t(w).$$

Reducing modulo three recovers the first signed letter uniquely and distinguishes the empty word. Subtraction and division by three give injectivity. Every signed coordinate permutation acts on the letters and on $t$ compatibly. See [Address](TargetBareDifferences/Address.lean) and [Frame](TargetBareDifferences/Frame.lean).

Let $\mathbf1$ denote the vector all of whose coordinates are one. Dilate sites about $\mathbf1$ by three. Represent the bond $(x,i)$ by the middle bond
$$M(x,i)=(\mathbf1+3(x-\mathbf1)+e_i,i).$$
Its endpoints avoid all sites $\mathbf1+3t$. The middle bond of a reversed triple is the reversed middle bond. For each nonempty $aw$, use the bond leaving $\mathbf1+3t(aw)$ in direction $a$, in positive-axis indexing. Apply to its matrix the scalar
$$b(U)=(2-\operatorname{tr}U)/4.$$
For $\mathrm{SU}(2)$ this is real and invariant under inversion, with values zero at $I$ and one at $-I$. These facts are proved in [Dilate](TargetBareDifferences/Dilate.lean), [Wiring](TargetBareDifferences/Wiring.lean) and [Colours](TargetBareDifferences/Colours.lean).

The writing map $E_w$ reads the original polynomial on the middle bonds and multiplies it by this scalar for nonempty $w$. It leaves gluino indices unchanged. To read the empty component $P_\varnothing$, fill the middle bonds with the input links and all other bonds with the identity. For $P_w$, $w\ne\varnothing$, change all bonds incident to the corresponding site to $-I$ and subtract the first evaluation. A tagged bond has just one endpoint of the form $\mathbf1+3t$. Hence $P_wE_v=\mathbf1_{w=v}\,\mathrm{id}$. Each fixed bond is incident to only finitely many such sites. Algebraic generation, preserving finiteness through sums and products, gives finite support of $w\mapsto P_w u$ for every label $u$. No infinite series in a field norm is needed. See [Components](TargetBareDifferences/Components.lean), [Paint](TargetBareDifferences/Paint.lean) and [Assemble](TargetBareDifferences/Assemble.lean).

Let $T_z$ translate gluinos by $z$ and links by $2z$. Define $C_z=r(T_z-T_{-z})$ and $J_\varnothing=F$, $J_{aw}=C_{e_a}J_w$ for a seed $F$. The linear maps
$$H=\sum_w J_w P_w,\qquad B_a=\sum_w E_{aw}P_w,\qquad D_i^0=(B_{+i}-B_{-i})/2$$
then satisfy $HE_\varnothing=F$, $HB_a=C_{e_a}H$, $HD_i^0=C_{e_i}H$. The factor $1/2$ uses the two opposite signed codes. The finite-torus action of $T_{e_i}$ is exactly `OneSite.shift` at every site. This uses the carry sign on a shifted gluino generator, including a wrap, and the doubled link shift. Invertibility gives `shiftInv` for the other direction. See [Difference](TargetBareDifferences/Difference.lean), [Seams](TargetBareDifferences/Seams.lean) and [Central](TargetBareDifferences/Central.lean).

## Keeping the original columns and their symmetries

The physically prescribed labels need to stay at their original arguments. For $k$ nested middle-bond embeddings let $A_k$ read on $M^k$, $B_k$ fill those bonds with the input links and the rest with identities, and $S_k$ erase the bonds in the range of $M^k$. Define
$$P^{(k)}=E_\varnothing S_k+B_k(1-S_k).$$
Since $S_k A_k$ evaluates at the all-identity link field, $E_\varnothing$ and $B_k$ agree on its image. Thus $P^{(k)}A_k=1$. On the other hand, $2(x_i-1)+1$ is odd, nonzero and multiplied by three at each middle-bond embedding. Consequently each fixed bond eventually avoids the image. Algebraic generation and then a finite basis give $P^{(k)}=E_\varnothing$ on any prescribed finite-dimensional family for all sufficiently large $k$. The depth used here is chosen once for the range of `reference`. There is no uniform support bound on the entire bare algebra. See [Depth](TargetBareDifferences/Depth.lean), [Splice](TargetBareDifferences/Splice.lean) and [Preserve](TargetBareDifferences/Preserve.lean).

Now put $D_i=A_k D_i^0 P^{(k)}$, $L=HP^{(k)}$. Then
$$L D_i=C_{e_i} L,\qquad L A_k E_w=J_w,\qquad L\,\mathrm{reference}=F\,\mathrm{reference}.$$
The coding is a choice of linear labels. It imposes no change on the underlying probability law. In particular the scalar tag is read in auxiliary evaluations of a polynomial. A physical field is never conditioned on all its unused bonds being exactly $\pm I$.

Right angles act about the original affine center. Signed permutation covariance of the bonds, substitutions, and finite sums gives covariance of the four $D_i$ with the **column** $M_{ji}$ of the rotation. Time reflection reverses the sign of component 3 only. The adjoint reverses products and conjugates coefficients. Only real central scalars and additive relations are moved through it. Consequently the realized mixing preserves the applicable symmetries of its seed. For this step see [Natural](TargetBareDifferences/Natural.lean), [Directions](TargetBareDifferences/Directions.lean), [Vectors](TargetBareDifferences/Vectors.lean) and [Equivariance](TargetBareDifferences/Equivariance.lean).

Use the previous [extension](../target_bare_clover_20270101/TargetBareClover/Extension.lean) for a map on the independent columns. Restriction gives the converse, including the reality criterion if imposed. For unrestricted spectators first average the seed over the finite right-angle action. This projection fixes any allowed seed. [Family](TargetBareDifferences/Family.lean) includes the identity example and the option to extend prescribed target columns while retaining the action on the complementary subspace. The conclusion concerns the mixed readings. Commutation of the formal prefix operators on all uncoded labels is not required.

## A derivative on the quotient without an intertwining hypothesis

Let $X$ be one raw array and $\pi:X.R\to V$ the surjective linear map of the limit. For a bare inclusion $\iota$ define
$$L_0(a,b)=\pi(X.b\,a+\iota b).$$
The original `IsBare.labels` and surjectivity imply that $L_0$ is onto. Choose a **linear** section $s$ over $\mathbb C$ and write $s(v)=(a_v,b_v)$. For all four directions use the same section and set
$$d_\mu v=\pi\iota D_\mu(\mathrm{ref}\,a_v+b_v).$$
This expression defines a linear operator even if one has no proof that a previously chosen map on raw representatives descends to the quotient.

At a designated slot use the actual label $X.b\,a_v+\iota b_v$ and the corresponding lifts at all other slots. The separated cutoff identity [`cutoff_limit_all_via_nullReference`](../target_product_bridge_20261231/TargetProductBridge/BareDerivative.lean) gives the derivative with a minus sign on the test. It uses the null reference and the bare finite-difference relation before a period limit. The differentiated test has support in the same compact set. Along the fixed strictly increasing period subsequence the eventual equality passes to the two limits. The limit identification at the original ordered product gives
$$W'(a,(d_\mu v,f),b)=-W'(a,(v,\partial_\mu f),b).$$
Here $a,b$ are arbitrary preceding and following words with the required disjoint supports. No local equality of renormalized and bare fields at finite cutoff has been asserted. See [Section](TargetBareDifferences/Section.lean), [Insertion](TargetBareDifferences/Insertion.lean) and [TestAction](TargetBareDifferences/TestAction.lean).

For each slot the original array is linear in its label. Apply the cutoff limit on a torus where the fixed supports are separated, then the period limit, and finally a linear section of $\pi$. [Linearity](TargetBareDifferences/Linearity.lean) uses only this order. In particular the following three physical tests can be stated before pointwise reconstruction. With $U_t(v)=W'(a,(v,t),b)$:

1. $\sum_\mu c_\mu U_{\partial_\mu t}(jJ_{\mu\alpha})=0$, where $c_3=i$ and the other $c_\mu=1$.
2. $U_t(T_{\mu\nu}-T_{\nu\mu})+\sum_{\rho,\sigma}\epsilon_{\mu\nu\rho\sigma}U_{\partial_\rho t}(R_\sigma)=0$.
3. $U_t(\delta_\alpha\bar\delta_\beta v+\bar\delta_\beta\delta_\alpha v)+2\sum_\mu \sigma^\mu_{\alpha\beta}b_\mu U_{\partial_\mu t}(v)=0$, with $b_3=1$ and $b_\mu=-i$ otherwise.

In the first two equations only the spectators are constrained to the finite space $M$. In the third equation $v$ is also in $M$. [Equations](TargetBareDifferences/Equations.lean) proves the equivalences, with the same-chirality zero equation retained separately. The other variation and current laws retain their full original quantifiers.

For the pointwise conclusion [Regularity](TargetBareDifferences/Regularity.lean) uses the raw section, the laws at fixed periods, lower momentum and approximation, and `pointsFromWords`. No differentiation law is used in the proof of that regularity. Apply the original theorem `isDerivative_of_smeared_product_words` to the lifted equation. Any two derivatives give identical distinct-point readings by uniqueness of the derivative of a scalar function. At collisions `pointsOf` is zero by definition. The integral of the products of the tests therefore also agrees. See [Independence](TargetBareDifferences/Independence.lean). This proves necessity of the three equations even for a different derivative satisfying the original law, without asserting equality of the two labels. Sufficiency uses the single linear lift.

## What remains

The last step takes the cutoff laws from the marked comparison, the right-angle rule, the many-word estimate and reflection from the actual auxiliary theorem and word comparison. The limit argument keeps the condition $\ell\le0$ at its original place. It gives no estimates of $\ell$ on its own. [Root](TargetBareDifferences/Root.lean) retains every selection quantifier of [OneInputs](../target_reconstruction_20261230/TargetReconstruction/Statements/OneInputs.lean).

The outstanding work includes choosing the physical fitted seed on the same history, proving the product and word bounds, the 26 marked null comparisons with arbitrary spectators, the whole-word comparison, the many-word bounds, and producing the remaining measurements on the selected limits. These include momentum and approximation, the three equations above, the other Ward data and short-distance interaction. The extra analytical work needed to justify this choice of seed cannot be inferred from a dimension count.
