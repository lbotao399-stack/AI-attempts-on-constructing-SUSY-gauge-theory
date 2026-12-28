# Chiral observables with component twists and flat spinors

We extend [Compact response](compact_response.md) to **nontrivial component holonomy** in the original interacting model. Use a fixed smooth bundle with component quadruple $a$, component image $D$ and reduction $K$ as in [Component kernels](component_kernels.md). In particular there is a realizable smooth sector. A tuple which fails the extension obstruction does not meet this hypothesis. All indices used for the response are nonnegative on the charged blocks, or all reversed with conjugate fields.

## 1. Framing and the charge graph

Let $H=G^0$, $F=G/H$. Use normalized Haar on $G$, a faithful collar narrow enough to force plaquettes into $H$, actual matter transport and the actual plaquette weight of [Regulator](regulator.md). Other invariant supported weights positive near the identity work for this fixed-cutoff argument. There is no split replacement of the link hops. Work first conditionally with component links in the seam representative of the **ordered** tuple $a$, using probability Haar on each actual coset. Then all link values are in $K$. Use

* one gluino block for each orbit $o$ of simple ideals under $D$, with $A_o$ half its index,
* the full central Lie algebra on the negative side of the matching calculation,
* the real $K$-irreducible blocks of the restricted matter, including multiplicities, with half-indices $L_b$.

Use the indicator of the prescribed list of indices. Formula [Component index (2)](component_index.md) gives the adjoint residues in its correction convention. The full integers at a smooth sample also follow by the common density formula. A fixed topology of nonzero index is sampled with minimal charged kernels on sufficiently fine meshes by Component kernels. The component frames on the lattice can be chosen to give the required seams. There is no assumption that a fixed *coarse* box realizes the indices.

Join an orbit to a matter block when its algebra acts nontrivially. This is independent of the chosen complex constituent of a real irreducible, since conjugate modules have the same set of edges. Use (5) of Compact response, or [the half-index calculator](chiral_probe.py) with `--indices`, on these vertices. Use the word $O$ from (2) there, with gluino projectors on unions of orbits. The bilinear $Q_b$ uses the $K$-invariant real metric. Neutral matter in the sense of Component kernels has $L_b=0$.

## 2. A projector one can calculate before seeing the connected links

On the neutral real coordinates of either spin color $R=\mathfrak g,W$, let
$$
         E_R=\bigcap_{\mu=1}^4\ker(R(a_\mu)+1),\qquad
         r_R=\dim_{\mathbb R}E_R,\qquad
         \Pi_R=V^{-1}{\bf 1}{\bf 1}^T\otimes 1_{\rm spin}\otimes P_{E_R}.
                                                                    \tag{1}
$$
Here the neutral coordinates are the $H$-fixed vectors, the action on them is through $D$, $P_{E_R}$ is the real orthogonal projector and the site vector has all entries one. Extend $\Pi_R$ by zero on charged summands. In the seam frame this is exactly the orthogonal projector onto the unavoidable flat spin-color zero modes. In a different frame transport the projector along with the links. The four cuts cancel on this space. This formula does not project out accidental charged zero modes.

Multiply $O$ by the following insertion, using the appropriate letter $L_R$ in each block,
$$
    \mathcal F=\prod_{R=\mathfrak g,W}\ \prod_{\varepsilon=\pm}
       \frac1{r_R!}
       \left(\tfrac12 L_R^T C P_\varepsilon\Pi_R L_R\right)^{r_R}.
                                                                    \tag{2}
$$
This is a product over the two species even if they carry equivalent representations. It is nonlocal in the sites when a flat pair is present. A neutral **matter** zero pair with no insertion forces every scalar and gluino reading to vanish because the corresponding Yukawa row is identically zero. For a central **gluino**, nonzero interaction with charged matter is possible. Formula (2) prescribes one reading in that case too. The projection depends only on component parallel transport and the spin seam.

To see the saturation exactly, on a zero space change the principal spinor to the sum with its algebraic partner. The determinant of this change is one. The kinetic term there now involves only the algebraic partner. Its Gaussian is unchanged. The factor (2) uses every summed zero coordinate of the selected space once. All further uses, including all interacting ones, vanish in its product. Thus all other rows can be projected to $1-\Pi_R$. The orientation relative to the remaining kinetic complement is fixed by inserting a small positive source on **both** chiralities. On a constant real line the highest coefficient is the same as the coefficient of the square of that mass, since the two chiral pairs must each occur once. Over $r_R$ lines the binomial factors give precisely the factorials in (2). Equivalently with source $b\Pi_R$ and all other spin rows projected, take the coefficient of $b^{2r_R}$ in the full oriented skew integral. Its sign is calibrated by the positive mass formula [Chiral sectors (3)–(4)](simple_chiral.md#2-the-mixed-determinant-on-the-kernel) or directly by $D+(1-D)b$ on the flat space. This retains the positive reduced singular product. Assigning an independent positive Pfaffian orientation to a subspace without this comparison could reverse the answer.

## 3. The coefficient in a fixed seam frame

Let $H_a(y,t)$ be the undivided conditional numerator with the index indicator, $\mathcal F$ and $O$. Put $L=\sum_b L_b$, $n=\dim W$ and $d=\dim G$. Then for every sufficiently fine fixed even mesh, $g>0$, $t>0$,
$$
 \begin{split}
           H_a(y,t)&=y^{2L}\sum_{\ell=0}^{2dV}h_{\ell,a}(t)y^{2\ell},
           \qquad h_{\ell,a}(t)\in\mathbb R,\quad h_{0,a}(t)>0,\\
      \lim_{t\to\infty}t^{nV+2L} H_a(y,t)&=y^{2L}h_{\infty,a},
                    \qquad h_{\infty,a}>0 .                            \tag{3}
 \end{split}
$$
The energy polynomial of [Compact response section 5](compact_response.md#5-scalar-integration-and-the-exact-bare-strength) again selects the first coefficient at any positive $t,y$. The ordinary word including (2) is nonzero except at a discrete set of positive masses at any fixed $y>0$.

We detail the changes to that proof. After (2) the active zero modes on which to perform the matching are exactly the charged ones. The projected $P_T$ part retains the regular covariance on the central complement. The projection commutes with $D,C,\Gamma$ and the real quaternionic structure. The two Gram determinant arguments remain valid, with the negative test on the remaining subspace compressed by $1-\Pi_{\mathfrak g}$. The spinor columns in that Gram formula already have values in this subspace. No projected coordinate is available as an extra interaction slot. The exponent bound and the charge count therefore give the polynomial and the same nonnegative real-form leading coefficient $P(w)$.

Strictness of the two zero-space ranks uses [Component kernels section 4](component_kernels.md#4-interpolation-on-an-orbit-of-simple-factors) and the integer matching. Neutral matter contributes no nonzero zero-space columns after (2). To control the negative profiles, use point sources for the unmatched matter as in Compact response. They separate the remaining matter kernel since the continuous algebra has no fixed vector in the charged summands and the projections onto the individual multiplicity copies detect nonzero global solutions. An onsite point map into the central gluino is permitted before applying the regular covariance.


There is one additional point about the inverse here. Let $f$ be such a sum of point sources from the kernel of the charged positive compression. The full reduced adjoint inverse $G_{\rm ad}$, extended by zero on all zero modes, satisfies at a minimal charged connection
$$
           D_{\rm ad}^{\rm cont}G_{\rm ad} f
                                 = f-\Pi_{\mathfrak g}^{\rm cont} f . \tag{4}
$$
Only the flat projection can remain on the right. If $G_{\rm ad}f$ vanishes in a negative test ball disjoint from the source points, (4) gives vanishing of the flat projection there. It is a smooth parallel spinor, hence vanishes everywhere. Now unique continuation on the punctured torus and local integrability give $f=0$. Therefore the full projected regular propagation still detects every nonzero unmatched input. Smoothing the point sources and taking the samples preserve all compressed ranks, including the negative tests. For the inverse comparison the flat projections are exact sampled projections and the charged estimates on the complement follow from the smooth spectral gap. Thus the strict profile construction works before the energy and scalar integrations. The latter use real orthogonal hopping, block diagonal in the **actual** $K$-modules, and the same common real skew Gaussian as in [Compact response (7)](compact_response.md). This proves (3).

## 4. Returning to the gauge-invariant measure

First define a based observable on the original links with value zero unless the based ordered component holonomies are $a$ and the component field is flat. Use the based component gauge change to put them in the seam frame, transform all fields, and use the index indicator and the word above there. Choices of lifts of the based change differ by connected gauge transformations and leave the answer invariant. The observable is invariant under all gauge transformations whose component at the base point is one. Average over a change at the base vertex with component $f\in F$ using weight $1/|F|$ each to make it fully gauge invariant. Transport the sector indicator as well as the word. This convention gives
$$
              I_G(\text{averaged observable})=|F|^{-3V-1}H_a(y,t).
                                                                    \tag{5}
$$
Indeed each term in the average has the same integrated value by compact gauge invariance. For the original based observable there are $|F|^{V-1}$ assignments in the component orbit of the seam field out of $|F|^{4V}$ total assignments. Probability Haar on the cosets therefore gives exactly (5), as in [Component sum (4)](component_sum.md). Summing an observable with unit weight on every conjugate tuple would use a different normalization. A sector weight zero for the vacuum causes no division anywhere in (3)–(5).

For example, with the reflection on every axis of $O(2)$ one has $r_{\mathfrak g}=1$. With no matter, the conditional vacuum vanishes but the product of the two constant-mode bilinears in (2) yields precisely the positive nonzero-mode factor. With charged matter the regular central covariance in (4) must still be used. The example and the orientation in (2) have [finite tests](check_component_kernels.py).

The construction includes any compact Lie group and any realizable smooth component background subject to the common index sign condition on the charged blocks and descent of the representations. It uses the original vectorlike matter at zero superpotential. It gives a fixed-mesh numerator. [The weak torus estimate](component_torus.md) shows why an observable of this kind need not persist in a limiting component sum.
