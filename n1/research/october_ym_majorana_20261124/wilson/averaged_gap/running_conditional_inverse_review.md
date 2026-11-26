# The inverse conditional joint matrix at logarithmic running

Independent AI scope review by OpenAI Codex.

Fix two ratio-three blocks and the original October branch hypotheses at fixed convolution order $J$. Let $b>0$, $z=b\beta$, $-k/\beta\le m\le0$, and $kb<64/137781$. Take $\beta$ sufficiently large for these fixed constants. The fine law is pure Wilson, absolute bare Pfaffian, or the [bounded three-mass Ward envelope][envelope], with positive normalization and its stated observables. Given the fine field $U$, the conditional expectation of $Q_2^*Q_2$ uses the original normalized October transition. Write it as $G_U$. In fine and intermediate slots the conditional joint matrix is
$$
 K_U=
 \begin{pmatrix}D_W(m)+Q_1^*Q_1&-\sqrt3 Q_1^*\\
 -\sqrt3 Q_1&3I+G_U\end{pmatrix}.
$$
Its inverse's lower-right block is $(D_1+G_U)^{-1}$ by the first Schur equation.

**Lower bounds on individual boxes.** The [nearest-shell estimate][shell] completes the local joint square on each nine-cell, keeping only its internal fine kinetic edges. Its lower bound is
$$
 d_\beta\|x\|^2+3\|y-Sx\|^2,\qquad
 \|S\|\le1/\sqrt3,\qquad
 \liminf_{\beta\to\infty}\beta d_\beta\ge 64/(137781b)-k>0 ,
$$
where $x,y$ occupy the fine and intermediate slots. Since $\|x\|^2+\|y\|^2\le(5/3)\|x\|^2+2\|y-Sx\|^2$, this gives a joint lower bound $c/\beta$ for all $U$. Omitted kinetic edges contribute nonnegative real parts.

On one fine nine-cell use the plaquette test at the fixed tolerance of the [coherent local comparison][coherent]. At $m=0$, conditional on the full fine field and tags, each of 216 internal outgoing links misses its specified noise cap with probability tending to zero as $b\beta$ increases. A union bound gives success on all 216 with probability at least $1/2$. At every successful tag and noise realization the local form is greater than $1/40$ times its joint squared norm; in the complement it is nonnegative. Thus a fine-good cell has conditional massless joint lower bound $1/100$.

Tile the final sites by disjoint rectangles of side lengths between $R$ and $2R$, where $R$ is a sufficiently large fixed integer. Use internal Neumann fine bonds in each box. On a box with at least half its nine-cells fine-good, its massless joint form $J_0$ bounds both $\|x_{\rm good}\|^2/100$ and the fine half-gradient $W$ plus $\|Q_1x-\sqrt3y\|^2$. For $f=|x|$ and its scalar box mean $\bar f$, half-volume and the scalar Neumann estimate give
$$
 \|x\|^2\le 4\|x_{\rm good}\|^2+5\|f-\bar f\|^2,\qquad
 \|f-\bar f\|^2\le(18R)^2 W/2.
$$
The latter uses the bound $4/(18R)^2$ on the first positive Neumann eigenvalue and the diamagnetic inequality. Hence $\|x\|^2+\|y\|^2\le C_R J_0$ using $3\|y\|^2\le2\|x\|^2+2\|Q_1x-\sqrt3y\|^2$. In a majority-bad box, adding $\|y\|^2$ gives a uniform massless joint lower bound since $\|x\|^2\le\|Q_1x\|^2+54W$. Absorb the negative term $m\|x\|^2$ on both types for large $\beta$. Thus, with $P$ projection onto intermediate sites in majority-bad boxes, $K_U+\operatorname{diag}(0,P)$ has uniformly positive Hermitian part. The original joint form separately dominates $a>0$ times the joint squared norm on good boxes plus $c/\beta$ times that on bad boxes, for constants independent of volume. In particular $\|K_U^{-1}\|\le C\beta$.

**Conditional probability.** Condition on the exterior of the fine internal bonds of the chosen box. A fixed fine plaquette can witness failure for at most a fixed number (depending on $J$) of distinct nine-cell anchors. At most $O_J(R^3)$ anchors have patch collars meeting a proper boundary. Thus a majority-bad box forces affected Wilson price at least $a_J v$, where $v$ is its number of final cells and $a_J>0$ depends on the plaquette tolerance. For the comparison denominator set every internal bond in a fixed identity cap of quaternion chord $\eta$. The affected price is then at most $C\eta^2v+C_\partial v/R$: a fully internal plaquette contributes at most $8\eta^2$, and each mixed plaquette at most two. Choose $R$ first, then $\eta>0$, so this cost is below $a_Jv/2$.

The 57 signed vacuum and marked numerator components of the Ward envelope are polynomials of separate one-link degree at most six. Its sum over masses of maxima within each mass is a norm on their value vector. One-link cap interpolation applied successively to this vector norm costs at most a fixed factor for each of $O(v)$ internal bonds, uniformly in all source positions and frozen exterior links. The same argument applies to the bare scalar absolute Pfaffian. The resulting bad-box conditional probability is at most $\exp(C_J v-\beta a_Jv/2)\le e^{-c\beta v}$ for large $\beta$; exteriors of zero conditional normalization are omitted. The numerator retains the full probability weight inside the box. There is no uniform-in-volume lower bound on an arbitrary signed partition involved.

For the direct embedded proof it suffices that the final periods be at least $2R$ and that the fixed frame patches fit in the fine cover, as they do eventually along logarithmic running at fixed physical size. A shorter axis can instead be taken as one whole circle with no proper boundary in that axis. Then all counting uses distinct physical anchors and plaquettes and boundary cost is still $O(v/R)$: only long, cut directions contribute. If a patch wraps, the local comparison must use the [periodic-cover argument for the one-cell marginal][cover]. Copies of a fine link on that cover cannot be sampled independently.

**Repair and removal.** Write $K_c=K_U+\operatorname{diag}(0,P)$. Weights constant on final cells commute through $Q_1$ and with $G_U$; the Wilson hopping changes in norm by at most $8(e^\alpha-1)$ for an exponential weight with rate $\alpha$ and nearest-cell distance. Uniform accretivity gives a deterministic kernel envelope $C e^{-\alpha d(i,j)}$ for $K_c^{-1}$, where $i,j$ index final cells (the number of physical slots per cell is fixed). For a source with cell norms bounded by a deterministic vector $u$, the norm at cell $i$ is bounded by the convolution of this envelope with $u$. Since each cell belongs to one box, the conditional probability bound and the finite uniform $\ell^1$ norm of the exponential kernel give
$$
 \mathbb E\|(K_U^{-1}-K_c^{-1})f\|^2
 \le C\beta^2\,\mathbb E\|\operatorname{diag}(0,P)K_c^{-1}f\|^2
 \le C\beta^2e^{-c\beta}\|u\|^2 .
$$
The resolvent identity alone has an additive error independent of separation.

**Uniform exponential decay.** In the nearest-neighbor box graph charge one for a good–good crossing and zero for any edge incident to a bad box. Let $d_U(i,j)$ be its shortest path cost. Conjugate $K_U$ by $e^{\alpha d_U(\cdot,j)}$ on both slots. All changed hopping entries are supported on good–good edges. Their quadratic form has absolute value at most $8(e^\alpha-1)\|v_{\rm good}\|^2$. Choose $\alpha>0$ so that this is at most $a\|v_{\rm good}\|^2/2$. The weighted matrix retains a joint lower bound $c'/\beta$, giving the deterministic point-to-point bound $C\beta e^{-\alpha d_U(i,j)}$.

For unweighted box distance $n\ge1$, a path of cost below $n/2$ can be made simple by deleting loops. If its length is $l\ge n$, at least $l/2$ edges touch bad boxes, so at least $l/4$ distinct boxes are bad. A bounded coloring of the boxes separates their enlarged test collars within each color; at least $l/(4M)$ of those bad boxes have disjoint collars, where $M$ is the number of colors. The conditional bound iterates on such a collection since every other retained event is measurable off the current internal variables. From one starting box there are at most $8^l$ paths and $2^{l+1}$ choices of sites on each path. Summing from $l=n$ gives
$$
 \Pr(d_U(i,j)<n/2)\le C e^{-c'\beta n}.
$$
The root mean square of an inverse block is therefore at most $C\beta(e^{-\alpha n/2}+e^{-c'\beta n/2})$. If $\beta\le n$, the factor $\beta$ is absorbed by decreasing the exponential rate. If $\beta\ge n$, the repaired comparison gives instead $C(e^{-\alpha' n}+\beta e^{-c\beta/2})$. For a fixed box-to-box block its operator norm is bounded by its Hilbert–Schmidt norm; applying the comparison to a basis of its input box costs only its bounded dimension. This also controls $n=0$. Hence at all sufficiently large $\beta$ and all separations the root mean square is bounded by $C e^{-c''n}$. The number of boxes in a radius-$j$ ball is at most $(2j+1)^4$. Minkowski's inequality and the row and column sum estimate for the exponentially decaying kernel give the same statement, with a smaller exponent, for arbitrary separated source and output sets and a source dominated sitewise by $u$. For supports $E,F$ and a source $f$ supported in $E$ with deterministic cell bounds $u$, the resulting estimate is
$$
 \big(\mathbb E\|\mathbf1_F K_U^{-1}f\|^2\big)^{1/2}\le C e^{-c\operatorname{dist}(E,F)}\|u\|_2.
$$
Fixed $R$ converts box distances to final-cell distances at a constant cost. A supremum over all unit vectors chosen after viewing $U$ does not follow from this mean-square source estimate.

This proves off-diagonal decay for every block of the inverse of the conditional mean joint operator. In particular it proves it for $(D_1+G_U)^{-1}$. The strict shell margin, fixed two ratio-three blocks and original conditional transition are essential hypotheses here. The inverses at individual outgoing configurations, their Pfaffian reweighting and a changing October ratio schedule have different hypotheses.

[shell]: haar_minorization_review.md
[coherent]: absolute_joint_mean.md
[cover]: rough_fixed_input.md
[envelope]: ../ward_ensemble/bounded_ward.md
