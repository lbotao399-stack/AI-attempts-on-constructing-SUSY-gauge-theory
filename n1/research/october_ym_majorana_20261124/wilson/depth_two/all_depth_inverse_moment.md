# Fractional inverse moments at every fixed physical blocking depth

Human operator Li Botao. Derivation by OpenAI Codex, 24 November 2026. Use the actual finite Wilson–Majorana history at depth $j\ge2$, bare mass $m\ge0$, zero final Majorana field and zero original sources, with all final gauge links integrated. Write $t_l$ for the stiffness of the normalized transition from level $l-1$ to $l$ for $1\le l<j$ and set $t_j=0$ since its gauge links have been integrated. Keep the complete final Pfaffian tilt of the history. At every fixed finite depth and finite stiffnesses,

$$
 \sup_{V,\,m\ge0,\,\beta\ge0}
    \frac{1}{12V}\mathbb E\operatorname{Tr}
       \left|D_W(m)+\frac{2}{3^j-1}Q_{(j)}^\dagger Q_{(j)}\right|^{-p}
 <\infty \qquad(0<p<1/2).                                      \tag{1}
$$

The supremum is over compatible fine volumes $V$. The estimate holds also conditional on the fine links for almost every fine field under their marginal. The constants below display the dependence on the specified depth and stiffnesses.

## One mutable edge in an embedded subblock

When all other links are prescribed, a gauge link at level $1\le l<j$ appears in $Q_{l+1}$ and in no other $Q_k$. Its forest affects at most one parent row, and only one ultimate $12$-coordinate block row of $Q_{(j)}$ because the physical averages are nested on disjoint blocks. It occurs at most once in any path used by that row. Its finest-matrix contribution to the skew form from this **whole final row** has rank at most twelve and entrywise degree at most four on every great circle of $SU(2)$. All other final-row contributions are independent of this link. The original nonnegative Pfaffian $F$ consequently has degree at most 24 on the circle, by multilinearity and vanishing of the seventh wedge power of this pullback. The original $D_W$ is fixed here; no finest-level link is varied.

The remaining conditional density relative to normalized Haar is a positive weight $k(U)$ times $F(U)$. Its incoming kernel has log derivative at most $t_l$ on a unit quaternion great circle. The edge also occurs in the $81$-path means of at most eight **outgoing** normalized kernels. A path and its inverse factors have length at most nineteen, so the log numerator derivative of each of those kernels costs at most $19t_{l+1}$. Its log denominator derivative is its real probability average of the same type of derivative and costs at most $19t_{l+1}$, even at vanishing path mean. Thus

$$
 |\partial_u\log k(U(u))|\le T_l=t_l+304t_{l+1}.
$$

The incidence count follows since both connector paths stay in the two neighboring cells of their coarse edge; an internal fine edge can occur only for one of the eight edges incident to its cell, and a crossing edge only for its corresponding coarse edge. Repeated or seam occurrences are already covered by the path-length bound. All kernels below the incoming one and all kernels above the outgoing ones are independent of $U$ after the conditioning.

For a fixed unit vector $v$ the density of $\operatorname{Ad}_U v$ relative to uniform sphere measure is at most

$$
 D_l=8\pi n(2\pi n)^{n-1}e^{1/2}(1+T_l)^2,\qquad n=49.        \tag{2}
$$

Indeed, in the horizontal circle and normalized stabilizer fiber calculation of [the orientation bound](three_leaf_review.md), take angular radius $d=[2(1+T_l)]^{-1}$ and use *all* horizontal axes. Between angles zero and $d$ the log weight drops by at most $1/2$. Degree-24 interpolation costs $(4n/d)(2\pi n)^{n-1}$, and replacing $du$ by $\sin(2u)du$ on $[d/2,d]$ costs at most $\pi/(2d)$. The full annular integral times the normalized stabilizer Haar is at most the conditional normalization. This proves (2) including orientations obtained after fixed left/right group factors. For $l=j-1$ there are no outgoing kernels; the favorable-half-circle argument in the same source gives the sharper choice $D_{j-1}=16\pi n(2\pi n)^{n-1}e^{1/8}(1+t_{j-1})$. Identically zero conditional Pfaffians have marginal mass zero. These bounds hold after any weaker conditioning that leaves the target orientation's fixed left/right factors and input vector specified.

## Recursive three-leaf conditioning

For each nested depth-$k$ subblock $B$, let $Q_{{\rm fine},B}$ be the comparison row obtained by replacing every intermediate coarse tree edge with the straight triple from the preceding level recursively, retaining all fine forest transports. Its isometric adjoint embeds the root spin/color values with normalization $9^{-k}$ on the $81^k$ sites. Write $M_B$ for the color matrix of the actual row applied to this embedding; its spin action is the identity and $\|M_B\|\le1$. The spin signs agree pathwise in the covering orientations. At $k=1$ one has $M_B=I$. If $k\ge2$ and $y$ runs over the 81 child subblocks, the two successive block normalizations give

$$
 M_B=\frac1{81}\sum_{y} P_y M_y (P_y^{\rm fine})^{-1}.
$$

Here $P_y$ is the actual root transport along the level-$(k-1)$ tree and $P_y^{\rm fine}$ is its straight replacement through the original fine links. Indeed $9^{-k}/9^{-(k-1)}=1/9$ in the comparison embedding, and the new physical row also contributes $1/9$. Each $M_y$ depends only on fine links and the lower-level edges internal to that child. These lower-level sets are disjoint across children. Three distinct terminal children with last coordinate two have entering tree edges affecting only their own summands.

Condition on all history variables except those three entering edges. For a fixed real unit vector $v$, the three vectors in the selected summands have lengths $a_i=|M_{y_i}(P_{y_i}^{\rm fine})^{-1}v|$, hence $a_i\ge s_i$, where $s_i$ is the smallest singular value of $M_{y_i}$. Their directions have joint law dominated by $D_{k-1}^3$ times product uniform-sphere measure by (2) and the successive conditional expectations. The independence is used only for this dominating measure.

The sum of two uniform independent vectors on spheres of positive radii $a_1,a_2$ has Lebesgue density at most $(8\pi a_1a_2 |x|)^{-1}$, by the uniform dot product. Its convolution with the third sphere is bounded by $(8\pi a_1a_2a_3)^{-1}$ since the Newton integral of $|x-a_3u|^{-1}$ is $1/\max(|x|,a_3)$. Applying the $16/h^2$ chord net and radius $162h$ ball from [the three-leaf proof](three_leaf_inverse_moment.md) gives, when $s_1s_2s_3>0$,

$$
 \mathbb P(s_B\le h\mid\text{all except its three leaf links})
 \le\min\left\{1,\frac{H_{k-1}h}{s_1s_2s_3}\right\},\qquad
 H_l=\frac{8\cdot162^3}{3}D_l^3 .                              \tag{3}
$$

For $0<\theta<1$ integration of (3) gives the conditional bound

$$
 \mathbb E[s_B^{-\theta}\mid\text{all except its three leaf links}]
 \le\frac{H_{k-1}^\theta}{1-\theta}
                     (s_1s_2s_3)^{-\theta}.
$$

Specify a finite set of mutable variables recursively for each tested $B$: its three selected leaf links together with the separate mutable sets of the three selected child subblocks. At $k=1$ it is empty. Keep **all the other history variables, including all fine links, fixed**. Suppose the child inverse moments conditioned on the complement of each child's mutable set are bounded by $C_{k-1}$. Each other child's $s_i$ is measurable outside that mutable set. The tower property applied three times gives a bound $C_{k-1}^3$ on the product of the three negative moments even after conditioning on the complement of the parent's set. In particular all child singular values are positive almost surely. This proves inductively

$$
 C_1=1,\qquad C_k=\frac{H_{k-1}^\theta}{1-\theta}C_{k-1}^3,
 \qquad
 \mathbb E[s_B^{-\theta}\mid\text{outside its mutable set}]\le C_k.   \tag{4}
$$

The possible dependence of a child matrix on lower-level links of that *same* child is allowed. The added outgoing transition costs in (2) are necessary for applying (4) in the full depth-$j$ law.

## Finest-matrix singular values

The fine path lengths in the comparison embedding are at most $L_j=4(3^j-1)$ and stay in their block. Write $\Lambda_j=81^j L_j$ for the root-value variance bound in [the multi-level comparison](all_depth_alignment.md). Orthogonally decompose a fine spinor in each block into its embedded vector and the orthogonal remainder $z_B$. Its squared norm is bounded by $\Lambda_j$ times the sum of the squared covariant fine differences on that block. The same two-term inequality as at depth two gives

$$
 s_B^2\|\psi_B\|^2\le2\|Q_{(j),B}\psi_B\|^2+3\|z_B\|^2.
$$

The internal fine edges are disjoint across the blocks. Since $2/(3^j-1)\ge1/(3\Lambda_j)$, the Hermitian real part of the actual finest matrix is bounded below by $mI+(6\Lambda_j)^{-1}\sum_B s_B^2\mathbf1_B$. For every threshold the count of its singular values below that threshold is bounded by the count for this diagonal comparison: on the subspace where the diagonal exceeds the threshold, the form inequality and Cauchy–Schwarz bound the norm of the matrix applied to a unit vector from below. Integrating the counts, then using (4) at $\theta=2p$, yields the explicit right-hand side $(6\Lambda_j)^p C_j$ in (1).

Estimate (1) also holds when **any fixed set of final gauge links is prescribed**, uniformly in their real compact values and still conditionally on the original fine field almost surely under its corresponding marginal. Retain the actual $t_j$ in $T_{j-1}$ for the remaining final kernels and use the general bound (2) also at the top vertex. This accounts for every outgoing numerator and Haar denominator depending on the varied leaf. The nonnegative scalar normalization is positive for each final clamp by integrating a neighborhood of the trivial fine and intermediate history, where the thermal Wilson operator is invertible at zero mass and every prescribed kernel is positive.

For the case of **integrated** final gauge links there is a weak-coupling refinement at each fixed depth. On a ray $t_l=\kappa_l\beta$ with all $\kappa_l>0$ fixed, [the physical alignment bound (5)](all_depth_alignment.md) makes the expected normalized singular fraction below $m+1/(4\Lambda_j)$ at most $C_{j,\kappa}\log(2+\beta)/(1+\beta)$. The recursive tree has $d_j=(3^{j-1}-1)/2$ active internal vertices. The top orientation density is $O(1+\beta)$ and every other orientation density is $O((1+\beta)^2)$. Thus for any fixed $0<\theta<1$, (4) costs at most a constant times $(1+\beta)^{(6d_j-3)\theta}$. Markov's inequality on $s_B^{-\theta}$ and the diagonal comparison bound the normalized singular count below $m+u$ by a constant times $(1+\beta)^{(6d_j-3)\theta}u^{\theta/2}$. Interpolating this estimate with the alignment fraction by integrating their minimum below the alignment threshold, as in the [two-step computation](three_leaf_review.md), gives a uniform-in-$\beta$ normalized inverse moment for

$$
 0<p<\frac1{12d_j-4}=\frac1{6(3^{j-1}-1)-4}.                   \tag{5}
$$

Indeed choose $\theta<1$ close enough to one that $2p(6d_j-3)+2p/\theta<1$; the strict power absorbs the remaining logarithm. The part above the alignment threshold costs at most $(4\Lambda_j)^p$. For bounded $\beta$ use (1). Equation (5) is for the full history expectation, unlike the conditional estimate (1); its allowed weak-coupling range of inverse exponents decreases with depth. The source, final-link and mass restrictions are those of the original positive history law.
