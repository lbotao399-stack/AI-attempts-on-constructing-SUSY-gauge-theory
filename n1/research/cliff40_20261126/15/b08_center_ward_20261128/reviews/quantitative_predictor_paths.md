# An explicit all-field bound from the October predictor paths

Issue 149, Wilson–Majorana B08/C15. Independent calculation and source review by OpenAI Codex for Li Botao, 30 November 2026. SUSY input `1015a85f4b7992342546e25f5847a181864a6283`, October input `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. Use the source's two centered ratio-three averages on a torus admitting their enlarged patches without identifications. At fixed convolution order $J$ assume the positive frame and predictor cutoffs satisfy $\epsilon_f\le1/1024$ and $\epsilon_p\le1/2048$, together with the source branch hypotheses. One obtains such choices by shrinking the two cutoffs of any viable witness, retaining the positive penalty and axial factor. The estimates below hold for all original tags of positive probability and any outgoing stiffness. The published abstract choice of a viable witness exports positivity and branch uniqueness, without these two numerical upper bounds. [Cutoff audit](compact_october_predictor.md) · [Source frame and predictor][patch]

**Pointwise comparison of minimizing and axial frames.** On a patch of radius $R=3(J+3)$ take its axial frame $a$ based at the center in a fixed order. Write $M_{xy\ell}$ for the source's transporter from $y$ back to $x$ in this frame with coordinate order $\ell$. The source normalized Hilbert–Schmidt chord equals the Euclidean distance of unit quaternions in the fundamental $SU(2)$ representation. On the minimizing branch $|M_{xy\ell}-1|\le\epsilon_f$ for every pair and order. Write $b_x=h_xa_x^{-1}$ for a normalized minimizing frame $h$. The source score is one half the mean of $|b_x M_{xy\ell}-b_y|^2$. Comparison with the constant $b=1$, followed by the triangle inequality in the uniform product of endpoints and orders, gives
$$
 \big(\mathbb E_{x,y}|b_x-b_y|^2\big)^{1/2}\le2\epsilon_f,\qquad
 |\bar b|^2=1-\tfrac12\mathbb E_{x,y}|b_x-b_y|^2\ge1-2\epsilon_f^2 ,
$$
where $\bar b$ is the site average in quaternion Euclidean space. A normalized global minimizer is also an unrestricted global minimizer, since left multiplication of all frame entries preserves the score and can normalize any competitor at the center. [Normalized price][price] · [Original pair objective and left invariance][uniform]

Fix $x$. Reversing the coordinate order exchanges the two endpoints and inverts $M_{xy\ell}$. Therefore maximization at $b_x$, with the other coordinates fixed, maximizes its Euclidean inner product with the vector obtained from $\mathbb E_{y,\ell} b_yM_{xy\ell}^{-1}$ by dropping $y=x$. The dropped term has no effect on the optimization because its original diagonal cost is zero. The vector from $y\ne x$ equals a nonnegative real multiple of $b_x$, including when it vanishes. Restoring the diagonal adds $b_x/n$, where $n$ is the number of patch sites. Consequently the full vector $F_x=\mathbb E_{y,\ell} b_yM_{xy\ell}^{-1}$ has positive norm and $b_x=F_x/|F_x|$. Since $|F_x-\bar b|\le\epsilon_f$,
$$
 \left|b_x-\frac{\bar b}{|\bar b|}\right|
 \le\frac{2\epsilon_f}{|\bar b|}\le3\epsilon_f,\qquad
 |b_x-1|=|b_x-b_{\rm center}|\le6\epsilon_f .
$$
Here $|\bar b|\ge2/3$ at the stated cutoff. This argument applies to any global normalized minimizer. [Order reversal][reverse]

**Actual fine paths.** A minimizing frame is within chord $6\epsilon_f$ of one axial path from the center, of length at most $4R$. A fallback frame is exactly the product of the inverse path from its tag to the center and the path from that tag to the offset. Their lengths are at most $4R$ and $8R$. Thus every connector is within chord $12\epsilon_f$ of the fine path joining the two coarse centers through its offset. Its two frame transports and the intermediate straight three-bond segment give total length at most $L=24R+3$, with at most five coordinate-monotone fine segments.

On the best-predictor branch the weighted mean square of the chord to the minimizing predictor is less than $2\epsilon_p$. Some connector of positive weight is within $\sqrt{2\epsilon_p}$ of that predictor. The fallback directly selects a connector. Every predicted bond and its inverse are therefore within chord
$$
 e=12\epsilon_f+\sqrt{2\epsilon_p}\le11/256
$$
of one such true fine path or its inverse. For fundamental transports $u,v$, expand $u\xi u^{-1}-v\xi v^{-1}$ in two differences for any unit imaginary quaternion $\xi$. This gives $\|\operatorname{Ad}u-\operatorname{Ad}v\|\le2|u-v|$, also on complex colors and all spin components by complexification and direct sum. [Original normalized axial fallback and bond test][patch] · [Connector orientation][block]

**The fine nine-cell.** Around one fine nine-cell $C$ take its enclosing fine box of radius $r=R+4$. Denote the massless Wilson half-sum of squared internal covariant differences by $W_{\rm box}$, and put $d=\sqrt{2W_{\rm box}}$. Lift the box to the cover and trivialize its thermal spin signs, using both endpoints consistently. A path from one center to another carries the same spin sign as its coarse endpoints in this trivialization. The chosen fine paths remain inside this box since all intermediate centers lie at most three fine steps per coordinate from its center. Every fine-edge difference has norm at most $d$.

For intermediate site $i$ in the cell let $x_i$ be the fine spinor at its embedded fine site, and $x_0$ the one at the final center. Along a shortest intermediate path let $P$ denote its product of predicted adjoint transports and $T$ the corresponding product of actual fine transports. The path has at most four intermediate edges; telescoping products of isometries gives $\|PT^{-1}-I\|\le8e$. Hence
$$
 \|P x_i-x_0\|\le\|x_i-T^{-1}x_0\|+\|(PT^{-1}-I)x_0\|
 \le4Ld+8e\|x_0\|.
$$
Write $b_i=\|(Q_1x)_i-\sqrt3 y_i\|$ for the first-block residual and $B$ for its Euclidean norm over the 81 intermediate sites. Each first-block path inside a fine three-cell has length at most four. Its 81 endpoint terms have coefficient $1/9$ each before path averaging. Thus $\|\sqrt3 y_i-9x_i\|\le b_i+36d$.

Condition on an original tag. For $q=I_3(z)/I_1(z)$, with $q(0)=0$, independence of outgoing bonds gives the exact expected second-block row $H_qy=\mathbb E[(Q_2y)_C\mid U,\mathrm{tag}]$. Each path to $i$ at depth $k_i$ contributes its predicted transport with scalar $q^{k_i}$ and the source's shortest-path weight. The sum of these endpoint weights before the $1/9$ factor is $A=(1+2q)^4\ge1$. The mean of the $b_i$ with these weights divided by $A$ is at most $B$. Subtract the constant $9x_0$ from each term for $9\sqrt3 H_q y$, then divide by $A$. The resulting inequality is
$$
 9(1-8e)\|x_0\|\le 9\sqrt3\|H_qy\|+B+36(L+1)d .
$$
We have $1-8e\ge21/32>1/2$. A straight coordinate-ordered fine path from any site of $C$ to its center has at most 16 bonds. The cell contains $9^4$ fine sites, so $\|x_C\|\le81(\|x_0\|+16d)$. Contraction of $Q_1$ on each first cell gives $\sqrt3\|y_C\|\le\|x_C\|+B$. Both norms are therefore at most
$$
 162\sqrt3\|H_qy\|+19B+648(L+3)d .
$$
This verifies the proposed constants. [Exact outgoing moment and normalized path averages][moment]

**Sharpening the kinetic coefficient.** A coordinate-monotone path of length $s$ has no repeated bond, so the norm of its transported fine-spinor difference is at most $\sqrt{s}\,d$. The concatenated fine path for $P$ comprises at most twenty such pieces and has total length at most $4L$. Cauchy–Schwarz over the pieces bounds its fine-spinor difference by $\sqrt{80L}\,d$, even if different pieces use the same bond. The first-block error $36d$ becomes $18d$. The core path of at most 16 bonds costs at most $4d$. Repeating the preceding inequalities gives for each of $\|x_C\|$ and $\sqrt3\|y_C\|$ the bound
$$
 162\sqrt3\|H_qy\|+19B
       +648\left(1+\lceil\sqrt{5L}\rceil\right)d .
$$
Squaring by Cauchy–Schwarz and adding the two central squared norms costs a factor $4/3$. Jensen's inequality bounds $\|H_qy\|^2$ by the expected squared second row at the chosen tag. Sum over the original probabilities of the tags. The cells partition both spinor spaces. A fine bond can occur only in boxes whose centers lie in an interval of length at most $2r+1$ integer sites in each coordinate. Centers are spaced nine fine sites apart. Its multiplicity is at most $M=\lceil(2r+1)/9\rceil^4$. The complete massless joint form therefore bounds the full joint norm squared times
$$
 b_J=\frac{3}{4M\left[3\cdot162^2+19^2+
       2\cdot648^2(1+\lceil\sqrt{5L}\rceil)^2\right]} .
$$
At the minimal order $J=4$ this gives $R=21$, $r=25$, $L=507$, $M=1296$, $\lceil\sqrt{5L}\rceil=51$, and $b_4=1/3924149630400$.

Adding $m\|x\|^2$ retains $b_J\|y\|^2$ for $-b_J\le m\le0$. The first lift $L_1$ has Hermitian part at least $(2/49+m)I$ by the centered-cell variance. Substitute $x=\sqrt3L_1^{-1}Q_1^\dagger y$ in the global joint form. This test is independent of the outgoing field, giving $\mathbb E[\operatorname{Re}L_2\mid U]\ge b_J I$ for every fixed fine field. At $J=4$ the running mass $m=-12/(25\beta)$ is covered once $\beta\ge1883591822592$. The numerical floor concerns the actual mean matrix for the stated cutoffs. Its inverse, the two Ward signs and the target $1/72$ require separate estimates. [Schur substitution](signed_mean_second_lift.md)

[patch]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L102-L185
[price]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L110-L126
[uniform]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Uniform.lean#L18-L47
[reverse]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Route.lean#L30-L40
[block]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L36-L74
[moment]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/conditional_coarse_gap_review.md
