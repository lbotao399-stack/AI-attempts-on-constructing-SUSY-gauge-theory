# Smooth gauge dependence of the sparse physical-row reduction

Issue #305, adjoint overlap C14/C15. Li Botao, operator. OpenAI Codex, derivation. Input `aef0a88ea57a9a90a107a5285b9737bac503d039`. In the [adaptive lift](adaptive_physical_block_lift.md) the choice of auxiliary averages changed discontinuously at a plaquette threshold. The following smooth choice retains its massless gap, locality and exponentially small exceptional integral. It gives volume-independent marked estimates at each intermediate width and exponential decay of the scalar two-link response.

## Smooth gauge-invariant weights

Use the same nested cells, widths and original means $Q_A$ as in the adaptive lift. For a face $f$ its squared adjoint chord is $d_f^2=4-(\operatorname{Tr}U_f)^2$, a smooth function on the link group. This follows from the fundamental eigenvalues $e^{\pm i\varphi}$ and the adjoint eigenvalues $1,e^{\pm2i\varphi}$. Fix the original $\eta=2^{-12}$ and a smooth real cutoff $0\le\psi\le1$ which is zero on $(-\infty,1/4]$ and one on $[1,\infty)$. For example, normalize the integral from $1/4$ to the argument of the function $\exp[-1/((u-1/4)(1-u))]$ supported in $(1/4,1)$ by its total integral, extending the primitive constantly outside. In a parent cell $C$ of side $l$ let
$$
 \mu_C=1-\prod_{f\ {\rm inspected\ faces\ of}\ C}
       (1-\psi(l^4 d_f^2/\eta^2)).
$$
Inspected faces have a vertex at graph distance at most four from a site of $C$. For **all** proper grid cells $A$ of side $a$ descending from the top $b$-cells, use the rows $\mu_C Q_A/(\sqrt7\,a)$, with $C$ their immediate parent of side $l=3a$. Denote the sum of their row Grams by $J$. It is globally smooth, gauge covariant, real and spin trivial. A zero multiplier gives zero rows. For row counts below, count all nonzero auxiliary rows with multiplicity, including rows supported in nested cells.

Every proper leaf selected in the sharp construction has a failed parent with $\mu_C=1$. Therefore the smooth $J$ dominates the sharp one as a positive form. A nonzero multiplier requires some inspected $d_f>\eta/(2l^2)$. The proof by counting witness faces in the adaptive lift and its [original-measure refinement](adaptive_compensated_reduction.md) applies with $\eta/2$ in this counting step. Consequently, keeping the original $t_b=2/(b-1)$,
$$
 \operatorname{Re}A\ge1/(28b^2),\qquad
 A=D+t_bQ_b^*Q_b+J,qquad
 \#\{\mathrm{nonzero\ auxiliary\ rows}\}\le C\min(b^4 E,\sqrt{VE}).
$$
Here $V=N^4$, $E=S_W/4$. Also $\operatorname{Tr}J\le C b^2 E$. At each side the cell projections have disjoint site supports, so $\|J\|\le\sum_{a\ {\rm proper\ ternary\ widths}}1/(7a^2)\le9/56$. The multiplication-weight conjugation at $\alpha=2^{-22}/b^2$ from the adaptive lift now costs, for $J$, at most $\sum_a 8\alpha/(7a)\le12\alpha/7$. With the costs $2800\alpha$ and $24\alpha$ for $D$ and $t_bQ_b^*Q_b$ respectively, the total is below $1/(56b^2)$. For any real graph-Lipschitz function $f$ of constant one,
$$
 \|e^{\alpha f}A^{-1}e^{-\alpha f}\|\le56 b^2.                        \tag{1}
$$

Stack all auxiliary rows under $\sqrt{t_b}Q_b$ in a fixed ambient row space. Then $A=D+F^*F$ for this stack $F$. The [original source and determinant identities](adaptive_original_terminal_ratio.md) use only this equality, the original rows and charge compatibility; they hold with this smooth matrix. A zero block of rows splits off an identity Schur block, and its normalized auxiliary Berezin integral is one including its orientation. Deleting all zero blocks therefore recovers the smaller space exactly, with its actual sign convention. On the running family and intermediate widths in the original-measure refinement, the omitted set with more than $\epsilon V/\sqrt\beta$ total nonzero rows still has exponentially small terminal and vacuum integrals in original vacuum units, for every fixed $\epsilon>0$. The weight product on the fixed ambient space is the one differentiated below.

## Marked derivatives

Write $\nabla_e$ for the invariant derivative from left multiplication of one fundamental link by the exponential of a traceless anti-Hermitian generator of norm at most one. Each occurrence can use a different edge and generator; repeated marks keep their given order. For every $j\ge1$,
$$
 \|\nabla_{e_1}\cdots\nabla_{e_j}J\|_1
   \le C_j b^{2(j-1)},\qquad
 |\nabla_{e_1}\cdots\nabla_{e_j}
       \log\operatorname{Pf}(CA)|
   \le C_j b^{2j}.                                                    \tag{2}
$$
The constants are independent of the field, $b$, and $N$; the cutoff function is fixed.

For a face put $T=1-\operatorname{Ad}U_f$. The real three-dimensional adjoint rotation has $d_f^2=\operatorname{Tr}(T^*T)/2$. The first marked derivative of $d_f^2$ has magnitude at most $C d_f$ and every higher derivative of fixed order is bounded by $C_j$, by differentiating the four link factors and their inverses. In a differentiated cutoff one has $d_f\le\eta/l^2$ whenever a derivative of $\psi$ is nonzero. The first derivative of its argument on this set is $O(l^2)$; every higher argument derivative is $O_j(l^4)$. In a derivative of total order $k$, each first derivative costs $l^2$ and each argument derivative of order $n\ge2$ costs at most $l^{2n}$. Thus a marked derivative of $\mu_C$ of positive order $k$ costs at most $C_k l^{2k}$. In differentiating the face product each mark can meet at most six faces, with at most $6^k$ choices of differentiated factors; the undifferentiated product has magnitude at most one. This avoids a factor equal to the volume of $C$.

Each site column of $Q_A$ is a spin-trivial transport along a monotone tree path times $a^{-2}$. A link occurs at most once in that path. Differentiating any marked list gives norm at most $C_j a^{-2}$ per site block, hence operator norm at most $C_j$ by the Cauchy–Schwarz site sum. Every product arising from differentiating $P_A=Q_A^*Q_A$ has trace norm at most $12 C_j$ since it factors through the twelve root coordinates. With one given nonzero derivative at a fixed side only boundedly many parents and children can contribute: the mark either belongs to a path in that child or touches an inspected face of its parent. The incidence bound is independent of the side and the torus volume.

For $j\ge2$ summing the bound $C_j a^{-2}(3a)^{2j}$ over the ternary sides gives the first inequality (2). For $j=1$ derivatives falling only on the projections cost $C\sum_a a^{-2}$. If the derivative falls on the cutoff, one of the at most six affected faces must obey $1/4<l^4d_f^2/\eta^2<1$. Consecutive values in $l$ differ by the factor $3^4$ in this test, so at most one side per face contributes. The $l^2$ derivative cost cancels the $a^{-2}$ coefficient. This proves the trace bound without a logarithm at first order.

The positive-band Wilson contour formula bounds the trace norm of any marked derivative of $D$ of fixed order by $C_j$: each term contains at least one fixed-rank marked hopping matrix and a bounded number of uniformly bounded resolvents and marked hopping factors. The original top projection obeys the same marked bound as a single scale of $P_A$. Hence the first inequality (2) holds for derivatives of $A$ as well. Differentiate the Pfaffian using $\nabla\log\operatorname{Pf}(CA)=\operatorname{Tr}(A^{-1}\nabla A)/2$. In a term with $s$ derivatives of $A$ of orders $j_1+\cdots+j_s=j$, there are $s$ inverse factors, each costing $28b^2$. The other factors cost $C_j b^{2(j-s)}$ with at least one measured in trace norm. This gives the second inequality (2) without a trace-volume factor.

## Separated two-link response

For two marked links let $d$ be the minimum graph distance of their fine endpoints and write the positive part of $u$ as $u_+=\max(u,0)$. Uniformly on the real admitted domain,
$$
 |\nabla_f\nabla_e\log\operatorname{Pf}(CA)|
 \le C b^4\exp[-2^{-22}(d-8b-16)_+/b^2].                             \tag{3}
$$
If $d\le8b+16$ this is (2). Otherwise no one parent and its inspected faces can meet both links. The mixed derivative of $J$ then vanishes, as does that of the original top projection. In the mixed derivative of $D$ a Wilson resolvent joins the two marked endpoint projections. For the same weights as in (1), its conjugate has norm at most ten by the [weighted Wilson contour estimate](first_lift_spin_structure.md). Both marked Wilson matrices have fixed rank and are supported at their endpoints. The mixed trace norm is therefore at most $C e^{-\alpha d}$, in either order of the resolvents.

In the product trace involving two first derivatives, the marked projection and smooth-pin terms are supported within distance $4b+8$ of their link and have bounded trace norm by (2). The marked overlap term is an integral of an endpoint-supported trace-norm-bounded matrix between two Wilson resolvents and a chirality matrix. Those exterior factors, conjugated by $e^{\alpha f}$, have uniformly bounded norm on the contour. For each pair of terms rotate the trace to put the two supported marked factors on either side of a product of one inverse $A^{-1}$ and these exterior factors (identities for a projection term). Between the separated supports this product has norm at most $C b^2 e^{-\alpha(d-8b-16)}$, by (1) with the distance-to-input weight; the remaining inverse product has norm at most $C b^2$. The trace-ideal inequality and finite contour lengths yield (3), including the term with the mixed derivative above. This proves smooth locality of the lifted scalar. The uniform original-normalized bound on the residual determinant ratio and analytic induction through subsequent gauge integrations remain open.
