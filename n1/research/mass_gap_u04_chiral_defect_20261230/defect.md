# From chiral imbalance to a power of the physical mass

## The two bulk matrices

All occurrences of $C,D,Z_m$ and $\Gamma$ refer to the original oriented U01 slots. The norm of a complex row is Euclidean. Duality inside the Pfaffian is bilinear. Write
$$
 M(A,X,Y)=\begin{pmatrix}A&Y^T\\X&0\end{pmatrix},\qquad
 X=F(Z_m-I),\qquad Y=F.
$$
By [the centered determinant](../mass_gap_u04_centered_border_20261230/WardContactBorder.lean),
$W_m^2=\det M(A_m,X,Y)$, with $A_m=CZ_m$. Define
$$
 d_*=\dim\ker M(A_0,X,Y).
$$
Only the upper-left block is evaluated at zero mass. Both matrices have the **same lower-left block**. This is the [actual definition](WardDefectOrder.lean) after applying the slot order. Simultaneous permutation preserves rank.

Suppose $F\Gamma=SF$ with $S=\mathrm{diag}(s_i)$ and $s_i=\pm1$. Let $J=-\mathrm{polarity}(H_W)$ for the actual mass-one Hermitian Wilson kernel. Use the two distinct unitary matrices
$$ L=\mathrm{diag}(\Gamma,-S),\qquad R=\mathrm{diag}(J,-S).$$
The [spin identities](WardDefectSpin.lean) give
$$ \Gamma A_0=-A_0J,\qquad (Z_m-I)J=\Gamma(Z_m-I),
   \qquad \Gamma+J=2\Gamma(I-D).$$
Consequently $LM(A_0,X,Y)=-M(A_0,X,Y)R$ by [Grades](WardDefectGrades.lean) and [Signed](WardDefectSigned.lean). The trace of the two generators together is $2(\nu-\sum_i s_i)$.

For any square $B$ with $LB=-BR$ and unitary $L,R$,
$$|\Re\operatorname{tr}(L+R)|\le2\dim\ker B.$$
Indeed the [partial inverse](WardDefectPartial.lean) $G=(B^\dagger B)^+ B^\dagger$ has $GB=I-P$ and $BG=I-Q$ for the right and left null projections. These projections have equal trace $\dim\ker B$. Trace cyclicity cancels the terms off $P,Q$. The inequality $|\Re\operatorname{tr}(U P)|\le \operatorname{tr}P$ follows by expanding the nonnegative squared Frobenius norms of $UP\pm P$. [Trace](WardDefectTrace.lean) and [Selection](WardDefectSelection.lean) thus give $d_*\ge|\nu-\sum_i s_i|$ on the original background, even for dependent rows.

## The determinant inequality

The new general [pad_bound](WardDefectPad.lean) is as follows. For square $A,B,V$ of size $N$, $A=B+\delta V$, $\delta\ge0$, and $\|A\|,\|V\|\le1$,
$$
 |\det M(A,X,Y)| \le
 \delta^{\dim\ker M(B,X,Y)}
 \prod_{i=1}^k\|X_i\|_2\,\|Y_i\|_2.
$$
No skewness, normality, or bound on $B$ is used. The Lean hypothesis `small` states contraction on the Frobenius norm of every right test matrix, which follows from the operator norm bound.

1. For a nonzero determinant $X,Y$ have full row rank. Normalize the rows separately, remembering the scalar product displayed above. The resulting invertible border scalings preserve the nullity at $B$. Zero determinants need no normalization.
2. Let $E$ be orthogonal projection off $\mathrm{im}(Y^T)$. A [block shear](WardDefectOutput.lean) replaces the bulk by $EA$ or $EB$ without changing the determinant or rank. In $M(EB,X,Y)(u,v)=0$, orthogonality now forces $Y^Tv=0$ and hence $v=0$. The [null projection](WardDefectKernel.lean) takes the form $\mathrm{diag}(P,0)$ with $XP=0$ and $EBP=0$.
3. Put $H=A(I-P)+VP$. The identity
   $$M(EA,X,Y)=M(EH,X,Y)\,\mathrm{diag}(I-P+\delta P,I)$$
   follows from $EAP=\delta EVP$. The [second determinant](WardDefectScale.lean) is exactly $\delta^{\operatorname{tr} P}$, also at $\delta=0$ with $0^0=1$.
4. For the first determinant let $T$ be orthogonal projection onto $\ker X$. A column operation replaces $EH$ by $EHT$. Since $PT=TP=P$, the two pieces of $HT=A(T-P)+VP$ are orthogonal in Frobenius inner product. Their [combined squared norm](WardDefectSplice.lean) is at most
   $$\|T-P\|_F^2+\|P\|_F^2=\operatorname{tr}T=N-k.$$
   Projection by $E$ cannot increase it. The two normalized rectangular borders cost at most $2k$. Therefore the squared Frobenius norm of the entire $(N+k)$-square matrix is $\le N+k$. The geometric mean of its squared singular values is at most one. [Factor](WardDefectFactor.lean) establishes the determinant bound.

## Restoring the physical scale

At a positive threshold $t$ right-precondition the bulk by the inverse of the [clipped singular-value matrix](../mass_gap_u04_actual_ward_gram_20261230/filter.md) $D_t$. The preconditioned $A_m$ is a contraction. The mass step is
$$ A_m=A_0+m(C-A_0),\qquad \|C-A_0\|\le1.$$
Thus $\delta=m/t$, $V=t(C-A_0)D_t^{-1}$ works. The lower border becomes $XD_t^{-1}$ and $\|X_iD_t^{-1}\|\le|1-m|\|F_i\|/t$. The rank of the comparison border is unchanged by the invertible preconditioner. [Compare](WardDefectCompare.lean), [Rows](WardDefectRows.lean) and [Mass](WardDefectMass.lean) give
$$
 |W_m|^2\le (m/t)^{d_*}\prod_i\bigl(|1-m|\,\|F_i\|_2^2/t\bigr)\prod_j\max(t,\sigma_j).
$$
When $m\le t$ any $0\le d\le d_*$ may replace $d_*$. The [optimization](comparison.md) only needs such thresholds. This derivation never divides by the Pfaffian of $A_0$ or $A_m$.
