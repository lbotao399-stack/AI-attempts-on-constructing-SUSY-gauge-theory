# Singular subspaces of the fixed-input conditional Wilson operator

Use the two ratio-three Wilson blocks, the original admissible October predictor at fixed convolution order, outgoing stiffness $z\ge91/25$, and $-1/2592\le m\le0$. Hold the fine field $U$ fixed. The conditional mean of the full second lift is
$$
 A_U=D_1+G_U,\qquad D_1=3I-3Q_1L_1^{-1}Q_1^*,\qquad
 L_1=D_W(m)+Q_1^*Q_1,\qquad
 G_U=\mathbb E[Q_2(V)^*Q_2(V)\mid U].
$$
Write $a_0=1/64-A$ for the constant after the [fixed-input localization loss][input], $b=1/64+3/2591$ and $h=47/2592$. That estimate gives $\operatorname{Re}A_U\ge a_0I-bB_U$, with $0\le B_U\le I$ the sum of squared bad-window weights. The [first-block estimate][lift] gives $\|Q_1\|\le1$, $\operatorname{Re}L_1\ge hI$.

For $0\le t<a_0$, let $\Pi_R$ and $\Pi_L$ be the projections onto the right and left singular subspaces with singular values at most $t$, including all zero modes. A vector $v$ in either subspace satisfies
$$
 (a_0-t)\|v\|^2\le b\langle v,B_Uv\rangle .
$$
Indeed $\|A_Uv\|\le t\|v\|$ on the right; on the left apply the same argument to $A_U^*$, whose Hermitian part is identical. At $t=1/66$, tracing separately and using the exact fixed-input constants gives
$$
 \operatorname{rank}\Pi_R=\operatorname{rank}\Pi_L
 \le\frac{b}{a_0-1/66}\operatorname{tr}B_U
 =\frac{256372505708615172096}{2559732192491824531}\operatorname{tr}B_U
 <101\operatorname{tr}B_U
$$
when $\operatorname{tr}B_U>0$. If $B_U=0$, both ranks vanish.

Let $d$ be the periodic nearest-neighbor distance in the graph of final nine-cells to the support of $B_U$. Set $W=e^{\alpha d}$, using the containing final cell for every intermediate and fine site. Each $Q_1$ row lies inside one final cell, so $Q_1$ intertwines the two weights. Every $Q_2^*Q_2$ is block diagonal on final cells, hence $G_U$ and $B_U$ commute with $W$. A nearest-neighbor fine hop changes $d$ by at most one, including at a thermal seam. For any $\delta=8(e^\alpha-1)<h$ this gives
$$
 \|WL_1W^{-1}-L_1\|\le\delta,\qquad
 \|(WL_1W^{-1})^{-1}\|\le(h-\delta)^{-1},\qquad
 \|WA_UW^{-1}-A_U\|\le\frac{3\delta}{h(h-\delta)}.
$$
The last inequality uses the resolvent identity in the displayed formula for $D_1$. Applying the hopping estimate to $L_1^*$ gives the same inequalities for the adjoint blocks.

Write $H$ for the self-adjoint double of $A_U$, with $A_U$ in its upper-right block and $A_U^*$ in its lower-left block. Write $H_0$ for the double formed after adding $bB_U$ to $A_U$. Its corrected block has Hermitian part at least $a_0 I$, so $\|H_0^{-1}\|\le1/a_0$. The projection of $H$ onto $[-t,t]$ is $\operatorname{diag}(\Pi_L,\Pi_R)$, by squaring $H$. Choose an isometry $X$ onto this subspace and let $S=X^*HX$, so $HX=XS$ and $\|S\|\le t$. Use the same weight on both summands. The weight is one on the support of the correction. Consequently
$$
 (WH_0W^{-1})WX=(WX)S+
 b\begin{pmatrix}0&B_U\\B_U&0\end{pmatrix}X .
$$
The norm of the last term is at most $b$. The change of the doubled operator under conjugation is the larger of the changes of its two off-diagonal blocks. Hence
$$
 \left(a_0-t-\frac{3\delta}{h(h-\delta)}\right)\|WX\|\le b .
$$
Choose $\delta=h^2(a_0-t)/12$ and $\alpha=\log(1+\delta/8)$. Since $\delta<h/2$, the conjugation cost is less than $(a_0-t)/2$. Thus for every $r\ge0$,
$$
 \|\mathbf1_{\{d\ge r\}}\Pi_L\|,\qquad
 \|\mathbf1_{\{d\ge r\}}\Pi_R\|
 \le\|\mathbf1_{\{d\ge r\}}X\|\le
 \frac{2b}{a_0-t}e^{-\alpha r}.
$$
This is an operator-norm estimate on the full subspace, including repeated singular values. It applies with the stated exponent at $t=1/72$, and at $t=1/66$ with that threshold's smaller $\alpha$. If the bad support is empty the low subspace is zero and no distance weight is needed.

For intermediate right and left vectors the fine Schur maps are respectively $\sqrt3 L_1^{-1}Q_1^*$ and $\sqrt3(L_1^*)^{-1}Q_1^*$. Their weighted norms are at most $\sqrt3/(h-\delta)$. Composing either map with its corresponding low singular projection therefore adds just this factor to the last bound on the fine tail. By adjunction the same bound controls the projection of $\sqrt3 Q_1L_1^{-1}f$ onto the left low subspace for a fine source $f$ supported at $d\ge r$. The estimates concern singular modes of the conditional mean at fixed $U$; an outgoing sample and a zero-energy inverse require separate control.

[input]: rough_fixed_input.md
[lift]: gauge_orbit_mean.md
