# Independent review of the one-sided kinetic determinant

Issue #305, main input __5e0e6f2e__. I checked [the one-sided physical determinant](kinetic_one_sided_source.md), Git blob __5ad834601a4afdf3899928d3338ca1c8e850af48__, including its exact-kernel assertions, against [the retained kinetic event](physical_covariant_laplacian.md), blob __9213f91f4353dc73d2712f01c45e26109689bbb0__, and [the Wilson form and heat estimate](plaquette_low_mode_count.md), blob __eabdc56e95619b72c8ac73711bea90fe9a2a365f__.

### Low dimension, Jacobian and Schur factor

Use $F=CDL^{-1/2}=U\Sigma V^*$ on the retained event, where $L$ is strictly positive. Let $P_-=V_-V_-^*$ denote its low right singular projection for the strictly subthreshold singular values, and $P_+=1-P_-$. For $v\in\operatorname{ran}P_-$, put $w=L^{-1/2}v$; this map is injective. Unitarity of $C$ gives
$$
 \|Dw\|^2\le\theta^2\langle w,Lw\rangle,\qquad
 (1-14\theta^2)\langle w,Lw\rangle\le\langle w,Ww\rangle .
$$
At $\theta\le1/\sqrt{28}$ the coefficient on the left is at least $1/2$. On the event $N^{-2}\le L$, asymptotically, so $L+N^{-2}\le2L$. Hence the transformed trial space is nonpositive for $L+N^{-2}-4W$ and its dimension is at most the number of eigenvalues at or below zero, inclusively. The cited heat-kernel argument for $L+N^{-2}$ bounds this by $3072\sum_x(4W(x))^2\le CE$. In detail its Birman–Schwinger map split at heat time $s(4W(x))=1/4$ has first operator norm at most $1/2$ and second squared Hilbert–Schmidt norm at most $768\sum_x(4W(x))^2$. A unit vector with singular value at least one has second-piece output norm at least $1/2$, giving the factor four in the count. Sites of zero potential contribute zero, or one may add a scalar positive regulator before the finite-dimensional limit. The bound is deterministic on this event and becomes $CV/\beta$ on its intersection with the retained action shell.

Write $Q=Q_b$, $X=CQ^*$, $Y=QL^{-1/2}$ and $M=F+tXY$. Then $M=C(D+tQ^*Q)L^{-1/2}$. Squaring the absolute Pfaffian removes its orientation and the positive square root of $\det(L)^{1/2}$ restores the factor $\det(L)^{1/4}$ in the top density. The left and right singular bases change only an absolute determinant phase. On the high coordinates the update is $\Sigma_++tU_+^*X YV_+$. Its determinant is $\det\Sigma_+\,\det(1+H)$ with $H=tYV_+\Sigma_+^{-1}U_+^*X$, including $H=0$ for an empty high block. The retained bound on $t\|Y\|/\theta$ gives $\|H\|\le C(\log N)^{-3/4}/\theta$. For $\|H\|<1$ the high block is invertible. Its subtraction from the low block replaces the row coupling by
$$
 1-tYV_+(\Sigma_++tU_+^*X YV_+)^{-1}U_+^*X=(1+H)^{-1},
$$
which proves the claimed dressed Schur formula without dividing by a low singular value.

### Direct identity at a detected exact kernel

The massive continuation used in the manuscript is well-defined at a fixed field: one follows both singular projections of the original whole high cluster, including every multiplicity at threshold. The finite gap from the strict low group persists for small mass. Continuous separate frames of the low input and output spaces give continuity of the absolute determinant even if singular vectors within the cluster cannot be chosen individually. The mass quotient in the proof is used only at nonzero mass.

An independent fieldwise identity avoids mass continuation. Define the auxiliary matrix $\widehat M=F+tXY P_-$ and $A=D+tQ^*Q$. The absolute determinant of $\widehat M$ is precisely the high product times the *undressed* low determinant in (1), because in the singular bases its low-output, high-input block is zero and its high, high block is $\Sigma_+$. Suppose first $T_b>0$, including fields at which $D$ is singular. Then $A$ is invertible. The terminal matrix $B=1-tQA^{-1}Q^*$ is a contraction:
$$
 \operatorname{Re}A^{-1}
 =A^{-*}(D^*D+tQ^*Q)A^{-1}
 \ge tA^{-*}Q^*QA^{-1},\qquad
 B^*B\le1.
$$
The first equality uses $\operatorname{Re}D=D^*D$ in the donor normalization. Expanding $B^*B$ proves the second assertion. Since $Y M^{-1}X=QA^{-1}Q^*$, one has $FM^{-1}X=XB$. Multiplication on the left by $V_+\Sigma_+^{-1}U_+^*$ gives $P_+M^{-1}X=V_+\Sigma_+^{-1}U_+^*XB$. Sylvester's identity now yields
$$
 \frac{\det\widehat M}{\det M}
 =\det(1-tY P_+M^{-1}X)
 =\det(1-HB).
$$
This is an equality of complex determinants in the fixed fine coordinates; the absolute square root is the desired physical ratio. If $d=\dim\ker D$, then on a detected field $Q$ is injective on $\ker D$, and $BQv=0$ there since $Av=tQ^*Qv$. Thus $HB$ has a null subspace of dimension at least $d$ on the $r$ terminal coordinates. Taking the determinant of the orthogonal-complement block of $1-HB$ gives the stronger absolute log-error bound $(r-d)[-\log(1-\|H\|)]/2$. At $d=r$ the two densities are exactly equal. The original estimate follows also at $d=0$.

If $T_b=0$, any nonzero $v\in\ker A$ has $\|Dv\|^2+t\|Qv\|^2=0$ by taking the real part of its quadratic form. Hence $L^{1/2}v\in\ker F\subset\operatorname{ran}P_-$ and $Y L^{1/2}v=0$. This vector is also in $\ker\widehat M$. Conversely the determinant identity on $T_b>0$ has nonzero right side when $\|H\|<1$, proving coincidence of the zero sets in the claimed asymptotic regime.

### Ordered words and integrated scope

On an invertible field the fine source exponent contains $(CD)^{-1}=L^{-1/2}V\Sigma^{-1}U^*$. Its high-pair contribution between the two real terminal rows is $b^{-1}YV_+\Sigma_+^{-1}U_+^*Q^T$. Only its ordinary-transpose antisymmetric part contributes to a Grassmann source bilinear. The negative of that part in the source exponential removes this contribution in the [original plus-sign convention](terminal_spectral_sources.md) with no extra factor of $C$ and with the noise contact unchanged. The high pseudoinverse on its isolated cluster has a fixed-field continuous massive limit. Multiplication of the full undivided source polynomial is therefore defined at null sectors as well. Its constant multiplier is one, so the lowest nonzero homogeneous source degree is unchanged. In any fixed word the remaining contractions cost the high covariance norm to positive powers; the pointwise physical top envelope bounds their unmodified coefficients. This recovers the stated absolute error on the retained event for each fixed ordered word.

At fixed $\theta$ the integrated multiplicative comparison and the absolute exceptional top weight give a relative error tending to zero in units of the unrestricted *top* integral. Its small exceptional term is already in vacuum units by the retained-event theorem. The growing low determinant and its $\det(L)^{1/4}\det(\Sigma_+)^{1/2}$ weight must still be estimated to bound the full ratio in vacuum units.

I accept the pinned manuscript's dimension, Schur and undressed low determinant estimates, with the direct detected-kernel identity above as an independent proof. Signed by OpenAI Codex, independent reviewer __source_review__.
