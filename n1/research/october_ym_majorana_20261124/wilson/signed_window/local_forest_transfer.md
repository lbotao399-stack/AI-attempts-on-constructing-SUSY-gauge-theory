# Signed transfer of local singlet terms in the actual hierarchical gluino pair

Take one physical cube of side $R$, fine spacing $a=R/b$, $b=3^j$, $j\ge1$. Each leaf coefficient of the [original hierarchical mean](../../../stage35_20261124/sources/hierarchical_majorant_obstruction.md) is its adjoint transport times $c=a^{5/2}R^{-4}$. Contract the two output colors with the invariant adjoint metric, with fixed unit spin rows. We bound specified terms in the leaf expansion of this polynomial. The complete four-component Majorana field and the signed partition are those of the [physical transfer](../../../stage35_20261124/sources/physical_resolution_transfer_bound.md), $|m|\le1/2592$. The output Gaussian contact, if added to a mean pair, is the separate known $R^{-3}c_b C^{-1}$. The following bounds concern the mean pair.

## Equal-time leaves in the same last child

At fine time $t$ and in the same last spatial child $i$, every path to a leaf $x$ has the ordered factorization $H_iV_{it}S_{itx}$. Here $H_i$ reaches the spacetime child root, $V_{it}$ is the common final temporal segment at that spatial root, and $S_{itx}$ is the final spatial path on slice $t$. The matrices act from leaf color to root color. Orthogonality yields exactly
$$
 (H_iV_{it}S_{itx})^T(H_iV_{it}S_{ity})=S_{itx}^TS_{ity}.
$$
This identity holds before any integration and for every value of the [averaged-link history](../../../stage35_followup_20261124/gauge/averaged_compact_block.md). After it is applied all intermediate kernels integrate to one when the terminal gauge is integrated. For each child output color, the remaining spatial row has squared norm $27c^2$. The jointly mapped source summed over the three colors is a gauge-invariant slice operator, with norm at most $3\cdot27c^2(18145/81)$ by the physical transfer bound (8). Its proof applies to the individual colored terms on the Fock fiber *before* restriction of their sum to the physical space. There are $(b/3)^3$ children for each of the $b$ times. Writing $B_{=}$ for this entire part of the contracted pair, the signed physical trace satisfies
$$
 |\langle B_{=}\rangle_m|
 \le 3\,\frac{18145}{81}b^4c^2
 =3\,\frac{18145}{81}\frac{a}{R^4}.                              \tag{1}
$$
For a product of $k$ such specified pair sectors, finite expansion assigns each pair a child, time and color. Group all factors of each time before taking the coherent map. Equation (8) on that full polynomial and Schatten Hölder between the distinct times bound the normalized expectation by the product of the $k$ right sides of (1), with each pair's own $a,R$. This retains same-time contacts. The invariant color sums at a given time are taken before restricting its operator to the physical space.

## Moving an original coherent endpoint across one temporal bond

Use the canonical coherent halves $\psi,\bar\psi$ of the original four-component Majorana field. Order the slab factors in increasing time as $\cdots F_0 K F_1 K F_2\cdots$. Here $F_t=F_m^{\rm can}(U_t)$ is the full positive Fock density and $K$ the electric Wilson convolution, acting identically on Fock modes. Scalar spatial Wilson multipliers commute with all the displayed same-slice Fock factors and are understood. The physical projector can be placed outside the one or two selected bonds. Indeed temporal gauge there sets the marked temporal transports to the identity, and one keeps the complete holonomy projection at a different seam. The original period is a multiple of three and the child paths do not wrap. The whole word is gauge invariant under the residual slice-independent vertex rotations before taking this projection.

Write $c_{x,s,p}$ for the annihilator at the child root spatial site $x$, coherent spin $s$ and basis color $p$ in the orthonormal three-dimensional adjoint basis. The canonical same-slice insertions are $F[\bar\psi_{x,s,p}]=F c_{x,s,p}^\dagger$ and $F[\psi_{x,s,p}]=c_{x,s,p}F$. Both bare operators commute with $K$ on the kinematic space. At time 1 write $F_1[L_p]$ for the complete source integral of any covariant spatially dressed row $L_p$ with output color at $x$. Up to the fixed original time-ordering sign, an earlier bare $\bar\psi$ therefore gives
$$
 \sum_{\substack{p=1,2,3\\\mathrm{adjoint\ metric}}}
   F_0 c_{x,s,p}^\dagger K F_1[L_p]
 =F_0 K
   \sum_{\substack{p=1,2,3\\\mathrm{adjoint\ metric}}}
    c_{x,s,p}^\dagger F_1[L_p].                                      \tag{2}
$$
For a later bare $\psi$ the reversed displacement is $\sum_p F_0[L_p] K c_{x,s,p} F_1=(\sum_p F_0[L_p]c_{x,s,p})K F_1$ with the same metric contraction. The sum at its new slice is gauge invariant. On inserting $F^{-1/2}$ on both sides, its norm is bounded by
$$
 3 C_\kappa \frac{\sqrt{18145}}9\,\sup_p \|L_p\|_2,
 \qquad C_\kappa=4\sqrt{7+1/2592}.
$$
This uses the bare one-coherent-half conjugation bound $\|F^{-1/2}c^\dagger F^{1/2}\|,\|F^{1/2}cF^{-1/2}\|\le C_\kappa$ and the exact single-row bound. The factors in (2) preserve the displayed order. Replacing them by an ordinary product of two equal-time Grassmann insertion maps would in general change the contact.

In the actual pair choose the earlier endpoint at the last child's spatial root, with the outward $\bar\psi$ component. Take the entire next-slice row of 27 spatial leaves in the same child, in an arbitrary unit Majorana spin row. The two histories share the path up to the earlier time at the child root. Their relative transport consists exactly of the one original temporal link at $x$ followed by the later spatial path. Thus (2) applies, with a factor $c$ on the earlier endpoint and $\|L_p\|_2=\sqrt{27}c$ on the later one. There are $2(b/3)^4$ ordered consecutive-time choices of this type. For their entire sum $B_{+1}$ the physical bound is
$$
 |\langle B_{+1}\rangle_m|
 \le\frac{2\sqrt{27}}{27}\,C_\kappa
        \frac{\sqrt{18145}}9\frac{a}{R^4}.                            \tag{3}
$$
The same bound holds with the later endpoint a bare $\psi$ and the earlier endpoint the complete dressed spatial row. The two stated sectors can overlap at root-root terms. Each estimate is separately for the specified part of the original mean pair.

## Positive two-bond contribution at matching coherent spin

For times $0,2$ of one last child, choose the two spatial root leaves, earlier $\bar\psi_s$ and later $\psi_s$. The residual temporal path is the product of the two actual fine temporal links. In temporal gauge both endpoints now move to the middle slice:
$$
 \sum_{\substack{p=1,2,3\\\mathrm{adjoint\ metric}}}
  F_0 c_{x,s,p}^\dagger K F_1 K c_{x,s,p} F_2
 =F_0 K\!
  \left(\sum_{\substack{p=1,2,3\\\mathrm{adjoint\ metric}}}
     c_{x,s,p}^\dagger F_1 c_{x,s,p}\right)\! K F_2 .                 \tag{4}
$$
The normalized middle insertion is the positive operator
$$
 F_1^{-1/2}\!
 \left(\sum_{\substack{p=1,2,3\\\mathrm{adjoint\ metric}}}
   c_{x,s,p}^\dagger F_1 c_{x,s,p}\right)\! F_1^{-1/2}
 =\sum_{\substack{p=1,2,3\\\mathrm{adjoint\ metric}}}
  (F_1^{1/2}c_{x,s,p}F_1^{-1/2})^\dagger
  (F_1^{1/2}c_{x,s,p}F_1^{-1/2}).
$$
It has norm at most $3 C_\kappa^2$. It acts nontrivially on physical states: the fixed Fock vector with all three colors of spin $s$ filled at $x$ and all other modes empty is a gauge singlet since the adjoint has determinant one. Multiplication of this vector by $F_1^{1/2}$ gives a physical vector on which the displayed positive quadratic form is nonzero. The physical transfer is injective at finite volume since $F$ and the scalar spatial Wilson weight are strictly positive and every electric eigenvalue $2I_d(\beta)/\beta$ is positive. The expectation of this middle insertion is strictly positive in its true thermal trace. Let $B_{+2}$ be the sum of the $(b/3)^4$ corresponding pair terms, with the overall Grassmann sign chosen in the transfer order of (4). Then
$$
 0<\langle B_{+2}\rangle_m
 \le \frac{C_\kappa^2}{27}\frac{a}{R^4}.                              \tag{5}
$$

Equations (1), (3) and (5) use the signed physical partition at every mass in the stated transfer interval, including the first scalar root whenever it lies there. The second and third estimates concern distinct original times with their temporal adjoint lines. Both fully spatially dressed distinct endpoints, interchild paths, and a prescribed general terminal gauge require further estimates.
