# Central two-form backgrounds through the adjoint blocking maps

## 1. What needs lifting

Take $S$ simply connected compact simple, $\Gamma\subset Z(S)$, $G=S/\Gamma$. Work on the four-dimensional cubical torus. Use lifted $S$ links $U$ with the plaquette weight on $b_p U_p$, for a fixed closed two-cochain $b\in Z^2(\Gamma)$, and an adjoint gluino. The faithful representation in the chord and weight is a representation of **$S$**. Use the caps of [Start](simple_start.md), tightened for [Center](center.md) and [Products](products.md) (2), also for all reference fields needing the index test. The lift change is
$$
                  U_e\longmapsto a_e U_e,\qquad
                  b\longmapsto b(da)^{-1}.                          \tag{1}
$$
The same convention is used at every level. These are genuine central cochains even for $\Gamma$ of exponent greater than two.

We give the geometric changes for the increasing-order history, at the reference revision of Start. The result is used for the comparison in [Flux transfer](flux_transfer.md). The reason for using lifted links is that the frame extension of Start section 3 is in $S$, which has $\pi_1=\pi_2=0$. A fit of frames directly in $G$ on the boundary of a two-face need not extend. The background may have *any* of the six periods, including those for which the empty massless integral is zero. We never choose a global flat connection in that class.

## 2. One step of cochains

Write $V$ for the fine and $U$ for the coarse links and use an odd ratio $L$. Let $P$ be the block projection on sites, sending each site to the index of its nearest block center. As a cubical chain map an edge maps to the corresponding coarse edge or to zero. A face maps to the coarse face if it crosses in both of its directions and to zero otherwise. This is the tensor product of the circle chain maps. Let $T$ insert a coarse site at its fine center, a coarse edge as its straight path of length $L$, a face as its $L^2$ squares and a cube as its $L^3$ cubes. Then $PT=1$. On the coarse lattice use
$$
                           b'=T^* b .                              \tag{2}
$$
It is closed with the same periods, since $T$ subdivides each coordinate two-torus once. The lift change (1) induces $a'=T^*a$ on $U$.

Use any actual block trees of [Repair section 2](../overlap_occupied_repair_dec24.md), with their shared choices. Let $l_x$ be the tree path from $TPx$ to $x$. For each fine edge $e:x\to y$ use an integer two-chain $F_e$ in the lifted neighborhood with
$$
                  \partial F_e = l_x+e-l_y-T P e,\qquad
                  c_e=b(F_e).                                     \tag{3}
$$
A chain exists by contraction of the coordinate box, with size bounded in terms of $L$. We take sides large enough for the neighborhoods of a plaquette, including their fillings, to lift. Evaluation is independent of the filling in the box by closedness. Equivalently evaluate on the universal cover of the lattice for these prescribed local lifts. For a face $p$ the sum $\sum_{e\in\partial p} F_e$ with orientations has the same boundary as $p-TPp$, because the tree paths cancel. Consequently
$$
             dc=b/(P^* b'),\qquad c_e=1\text{ on tree edges},
                           \qquad T^*c=1\text{ on coarse edges}.    \tag{4}
$$
For a tree edge the right side of (3) is zero, and on a subdivided straight edge the paths telescope at the roots and $PT=1$. Those chains are local cycles too. These formulas also apply across the chosen periodic seams with the corresponding local lifts.

In tree gauge form
$$
                      v_e=c_e V(l_x)V_e V(l_y)^{-1}.
$$
Its corrected background is $P^*b'$. Each plaquette holonomy after correction is conjugate to the original corrected holonomy. The transport on a subdivided coarse edge is the original straight transport by (4). Under (1), the new $v_e$ transforms by the central factor $a'(Pe)$, with value one for a collapsed edge. In fact the extra factor in $c_e$ is the inverse of $a(l_x)a(e)a(l_y)^{-1}a(TPe)^{-1}$. Thus $v_e$ and a replicated coarse link $u_e$, equal to $U_{Pe}$ or the identity, have exactly the same transformation law. All these changes of variables preserve product Haar on the free links of the tree slice. Conditional on the tree links, the other coordinates change by fixed left and right translations.

There is a convenient local description. In a contractible chart take a central primitive $z$ with $dz=b$. Use untwisted links $zV$ and $(T^*z)U$. Tree gauge for the first gives
$$
          (zV)(l_x)(zV)_e(zV)(l_y)^{-1}
                                 = z(TPe) v_e .                     \tag{5}
$$
Both the replica and this fine argument acquire the same extra factor. Any two such primitives on a rectangular chart differ by a central vertex gauge, since their ratio is closed. One can use a larger chart to include all stencils in a statement. A chart is chosen by a bound on the **whole** read set. We do not remove the flux merely on the set of the output anchors.

## 3. Sampling and repair in the presence of the background

For the site and bond rules of November section 7.1 use the following predictor. On the neighborhood of a coarse edge $b_1$ choose a primitive and use
$$
             Q_{b_1}^{b}(V)=(T^*z)(b_1)^{-1} Q_{b_1}(z V).
                                                                    \tag{6}
$$
The superscript denotes the background. Every rooted site frame used inside the predictor transforms at its two endpoints, by uniqueness in the minimizing branch and by the corresponding axial formula with the same tag on every other branch. The eligibility tests and the likelihoods are gauge invariant. Hence the primitive change cancels on the right side of (6). This also shows that adjacent edges share the same minimizing or sampled site choice where required. Under (1) the predictor gets the factor $a'(b_1)$, exactly as $U_{b_1}$. The noise discrepancy is unchanged. The Haar heat-type likelihood and all tag probabilities therefore integrate to one. If there is a separately stored frame from a root to a fine site, use the same convention with its prescribed reference path in place of $Tb_1$. Only its transport in a common frame enters (6).

Use the cell assignments and signed instructions of [Geometry](../overlap_spin_repair_dec25.md) and Start section 3. On every cell choose a primitive on a rectangular neighborhood containing its closure. The fit test uses the original $zV$. For a failed cell the already processed boundary is also read in this primitive. Choose the boundary fit by the rule of Start, prescribe the newly assigned links in the local chart and remove the primitive on those links. Here is one precise choice ensuring consistency of the Borel choices.

* Include independent Haar vertex frames for the fit on each potential cell, after the cell assignment, in addition to any site frames of the original rule. One can store them indexed by the possible bounded cells at their anchors, independently of the coloring. Apply the vertex frames to both the original argument and the processed boundary in the primitive, make the finite-net choice in the signed coordinates of Geometry, and undo the frames before undoing the primitive. Use this version of the same repair in the trivial sector too.
* A change of primitive on the closure is absorbed **exactly** by a change of these Haar frames. For a lower-dimensional boundary cell its earlier fit in its own chart is also a fit in the new chart, using the vertex ratio on that cell, which is contractible. Thus the extension proof of Start applies in the single chart for the larger cell, **simultaneously** on the assigned boundary. It needs only existence of the boundary fits. A passing cell retains the original links, since a passing fit restricts to its faces. The proof for each plaquette is on the cell containing that plaquette in its closure.
* The enlarged frame law has finite dependence with the same bounded stencil enlargement, and one choice is shared by all uses of a cell. The proof of independence of separated restrictions is unchanged, since these new variables have product law on their assigned records. On the protected smooth branch the argument is unchanged by repair, independently of the frames. On failed branches the test costs require only the bounded cell enlargement, genuine probabilities and measurable choices. They do not differentiate a net selector. The extra frames can be omitted for a gauge-equivariant choice of net on the local cells.
* Permute the marked cells, their frame arrays and their signed records together. The Chevalley action sends the central element to its inverse and preserves $\Gamma$, and the new Haar variables have invariant law. Thus these choices give covariance under the indicated transformations of **the background and fields together**. An individual magnetic class need not have every signed symmetry.

This constructs $V_*,U_*$ on the two lattices with the original backgrounds and arbitrarily small **corrected** plaquette caps. Every sufficiently good determination neighborhood is unchanged. Bounds on the number of support sites, the number of colors, and the number of fixed-order operations per cell are independent of the torus size. All steps take place before any identification of adjacent copies of the same internal instruction.

## 4. A compatible pair and the charge of a change

Apply (3)–(5) to the repaired fields. Clip $v_e$ toward the replica $u_e$ as in Repair (1), using the same small $d_0$ and the logarithm of $v_e u_e^{-1}$. Undo the multiplication by $c_e$ and the tree gauge to get $V_f$. The corrected plaquette of the replica is identity or a corrected coarse plaquette. Therefore the estimates of Repair (2) are
$$
      r(b_p(V_f)_p)\le\eta+8d_0,\qquad
      r(V_f(Tb_1)(U_*)_{b_1}^{-1})\le 2Ld_0 .                      \tag{7}
$$
Here $\eta$ bounds the corrected coarse chord, and $r$ is the faithful chord of Start. The second estimate uses $T^*c=1$. Every tree link is unchanged on this step. On the good neighborhoods the location estimate of Repair (3) holds by applying its proof to (5)–(6). Every actual change and the reads deciding it lie near a failed test. This includes absence tests of a hybrid. The real clipping costs and the open adjoint endpoint bounds use exactly the same chart estimates. For long one-particle paths one can work on the entire torus directly, since all the central multipliers in (3)–(6) disappear in the adjoint, and its uncorrected plaquettes satisfy the required small caps.

Put $m_*=2h^\vee$. On **every** admitted physical or repaired field with these periods,
$$
         2\dim(S)\,V_{\rm sites}-\operatorname{rank}\Pi
                 \equiv -m_* P(\beta)\pmod {m_*}.                  \tag{8}
$$
This is [Center (2)](center.md) for the adjoint and the same gapped path of reference projections as in Start section 2. On one lattice each hybrid from [Ordered changes](../overlap_occupied_regions_dec24.md) takes each plaquette from one of its two endpoints, at the **same** $b$. It therefore has the required corrected cap and (8). The rank **difference** of each pair of successive hybrids is a multiple of $m_*$. This justifies the operation $\mathcal P_{m_*}$ in Start (3) separately on every change. The rectangular substitution also preserves the residue since it preserves the charge of each centered word and (2) preserves the periods. The reference effects of particle filling have exactly the $2\dim(S)(V_c-V_f)$ shift there.

Consequently the unmarked **change operators** in the massless computation are neutral in the same finite cyclic sense as for trivial flux. The final coefficient need not be. A fixed magnetic class with $m_*P(\beta)\not\equiv0$ has zero empty coefficient and may have nonzero charged words. In the heat comparison the charge-carrying mass and endpoint excitations remain present, as in Positive products section 3. Only the reference changes are projected. These distinctions avoid a false chiral selection rule in the flux sum.

[The cochain calculation](flux_cochains.py) and [tests](check_flux_blocks.py) implement subdivision, the tree correction and arbitrary link reliftings, including for backgrounds of nonzero Pontryagin residue.
