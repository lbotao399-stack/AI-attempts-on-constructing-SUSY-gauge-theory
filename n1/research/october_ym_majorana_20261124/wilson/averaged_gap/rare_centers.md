# Reduction to bad cells in the sampled October transition

Use the two ratio-three blocks, boundary conditions and fixed patch of the [absolute joint estimate](absolute_joint_mean.md). On the admitted tori let $\mathcal B$ be the set of fine nine-cells for which a plaquette anywhere in the enclosing patch has chord greater than $\epsilon/2$, or an intermediate bond internal to the cell has chord error greater than $\eta=\kappa/64$ relative to its own tagged prediction. The patch tolerances and $\kappa=173/2052000$ are those of the [Wilson-law estimate](wilson_mean_gap.md). Fix the fine and intermediate gauge fields, a positive-likelihood tag and $|m|\le1/2592$.

For the second lift $L_2$, the numbers of singular values in $[0,h]$ and eigenvalues of its Hermitian part in $(-\infty,h]$ each satisfy

| Threshold $h$ | Upper count | Intermediate sites retained in the final Schur matrix |
|---|---:|---|
| $1/4608$ | $12|\mathcal B|$ | One center per bad cell |
| $1/72$ | $972|\mathcal B|$ | All 81 intermediate sites per bad cell |

**Proof.** In a good nine-cell the local Hermitian joint form on the fine and intermediate spinors $x,y$, including only its internal fine edges, dominates their squared norm times
$$
c=\frac{643}{21600}-\frac{\kappa}{2}
=\frac{121997}{4104000},\qquad c-\frac1{72}=\frac{64997}{4104000}>0 .
$$
The comparison uses $m=-1/2592$. Increasing $m$ adds a nonnegative fine term. In a bad cell impose that $y$ vanish just at its center. The [integer anchor certificate](anchor_complement.md) bounds the local form below by $(\|x\|^2+\|y\|^2)/17568$, and strictly above $\|y\|^2/4608$ if $y\ne0$. Summing, restore the nonnegative intercell fine bonds. For any such $y$ substitute $x=\sqrt3 L_1^{-1}Q_1^\dagger y$, with $Q_1$ the first block and $L_1$ its fine lift. The first Schur row vanishes and the remaining real form is $\operatorname{Re}\langle y,L_2y\rangle$.

For the second threshold let $y$ vanish at every intermediate site in each bad cell. There the fine form consists of the internal Wilson kinetic energy $W$, the first Gram term $\|Q_1x\|^2$ and $m\|x\|^2$. The [local variance inequality](anchor_complement.md#shortest-path-variance-on-an-anchor-cell) implies
$$
W+\|Q_1x\|^2+m\|x\|^2
\ \ge\ \left(\frac2{49}-\frac1{2592}\right)\|x\|^2
=\frac{5135}{127008}\|x\|^2>c\|x\|^2\quad(x\ne0).
$$
The full joint compression therefore has real part at least $cI$. Schur substitution gives $\operatorname{Re}\langle y,L_2y\rangle\ge c\|y\|^2$. At either threshold a larger low right singular subspace would intersect the tested space, where $\|L_2y\|\,\|y\|\ge\operatorname{Re}\langle y,L_2y\rangle>h\|y\|^2$ for $y\ne0$. The Hermitian min–max argument uses the same test space. Each intermediate site has twelve complex coordinates, giving both counts.

For the first threshold let $P$ project away from the bad centers. Eliminate the fine variables with $L_1$ and the remaining intermediate variables in $\operatorname{ran}P$ with $PL_2P$. Their charge-normalized Pfaffians are positive by the accretive homotopy and original site orientation in the [two-stage elimination](anchor_complement.md#pfaffian-retained-sources-and-locality). The Schur matrix on the bad centers has dimension $12|\mathcal B|$, reconstructs every kernel vector, and carries the full oriented joint sign. Its normalized Pfaffian is one for an empty remaining space. Gaussian elimination retains the shifted source rows and all inverse contractions in the external generators.

**Local source bound.** Now integrate the final links in the absolute joint law, take $-1/2592\le m\le0$ and set $z=b\beta$ for fixed $b>0$, with $\beta$ the Wilson inverse coupling and $z$ the outgoing stiffness. Write $p_{\rm bad}$ for the probability that a specified nine-cell is bad. The [entropy bound](absolute_joint_mean.md) gives $p_{\rm bad}\le C_b(1+\log\beta)/\beta$ for sufficiently large $\beta$, uniformly in the admitted tori. Whole-cell translations act unitarily, including at the thermal seam. Let $\Pi$ project onto the low right or left singular space, or the low Hermitian space, at the specified threshold. For $L_2^\dagger L_2$ or $L_2L_2^\dagger$ use $[0,h^2]$. For the coordinate projection $P_C$ on one cell and $V_2$ final cells,
$$
\mathbb E\,\operatorname{tr}(P_C\Pi P_C)
=\frac{\mathbb E\,\operatorname{rank}\Pi}{V_2}
\le
\begin{cases}
12p_{\rm bad},&h=1/4608,\\
972p_{\rm bad},&h=1/72 .
\end{cases}
$$
The corresponding fractions of all $972V_2$ modes are bounded by $p_{\rm bad}/81$ and $p_{\rm bad}$. For a field-dependent source $v$ of norm at most $M$ supported on $n$ fixed cells, positivity bounds $\mathbb E\|\Pi v\|^2$ by $M^2\min(1,12n p_{\rm bad})$ and $M^2\min(1,972n p_{\rm bad})$, respectively. The sign consequence here is $\mathbb P(\operatorname{Pf}<0)\le\min(1,V_2p_{\rm bad})$. A bound uniform in the volume on that probability and the signed Ward denominator remain open.

[Independent AI scope review](rare_center_reduction_review.md)
