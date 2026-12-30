# Removing the vacuum denominator

## The scalar recursion with a singular form

Let $B$ be skew and $F$ a rectangular row array. The following identity needs no rank assumption on either.
$$
  \mathrm{pairs}(\mathrm{cov}_{B},[F_i]_i)^2=\det(FBF^T).
$$
A sign change on the whole form is harmless here because its determinant vanishes in odd dimension. The Lean proof avoids any choice of phase.

1. [Ket](WardContactKet.lean) extends the finite ordered Pfaffian evaluation to an exterior functional for a general skew matrix $H$ in even dimension. On an equation row $uH$ the read is deletion by $u$.
2. [Wick](WardContactWick.lean) pairs equation rows by this deletion. The equation-word square from the [ordinary determinant proof](../mass_gap_u04_actual_ward_gram_20261230/determinant.md) cancels the squared vacuum when $H$ is invertible. It gives the scalar formula for invertible $H$.
3. [Double](WardContactDouble.lean) uses
   $$ H=\begin{pmatrix}B&I\\-I&0\end{pmatrix},
     \qquad H^{-1}=\begin{pmatrix}0&-I\\ I&B\end{pmatrix} .$$
   This $H$ is always invertible. Insert $(F_i,0)$, use [the doubled slot order](WardContactIndex.lean) in both factors and apply [scalar_square](WardContactScalar.lean). In particular the physical covariance $A^{-1}+C$ may be singular.

## A polynomial border

Combine the scalar formula with the [positive-mass read](signs.md) and the original vacuum square. At $m>0$ this gives $\det(A)\det(F(A^{-1}+C)F^T)$. For $Q=-(I+CA)$ the Schur complement of $A$ in the matrix $M$ below is exactly $F(A^{-1}+C)F^T$.
$$
 M=\begin{pmatrix}A&F^T\\ FQ&0\end{pmatrix}.
$$
Indeed $-FQA^{-1}=F(A^{-1}+C)$. [Schur](WardContactSchur.lean) proves the block elimination and [Physical](WardContactPhysical.lean) transports the actual slot ordering including the inverse. Since $C^2=-I$, $Q=Z-I$.

At fixed links both the Berezin read of the same free polynomial and the entries of $M$ depend continuously on $m$ by [Continuity](WardContactContinuity.lean). [Border](WardContactBorder.lean) passes to the endpoint **on these two expressions**. No inverse, division by a vacuum or continuous square root of a complex determinant occurs in that limit. At $g_\beta=0$ the weighted identity follows by multiplication by zero. The formula still holds for $k=0$, too many rows, singular row arrays and words saturating zero modes.

A second representation is useful for symmetry. With
$$
 L=\begin{pmatrix}A&F^T\\-F&FCF^T\end{pmatrix},
 \qquad
 S=\begin{pmatrix} I&0\\-FC&I\end{pmatrix},
$$
one has $SL=M$ and $\det S=1$ by [Shear](WardContactShear.lean). [Ordering](WardContactOrdering.lean) undoes the permutation of original slots on both sides. The [selection argument](selection.md) only needs $L$ to be invertible and allows a singular $A$.

## Cost without counting pairings

The first [unitary pencil](../mass_gap_u04_actual_ward_gram_20261230/filter.md) factor is $C$. Multiplication by $C$ writes $Q$ as $(1-m)/2$ times the difference of two unitaries, up to that unitary multiplication. Thus $\|Q\|\le|1-m|$ by [Factor](WardContactFactor.lean).

Let $D_t$ be the right singular-value preconditioner from the ordinary proof. Its determinant has absolute value $\prod_j\max(t,\sigma_j)$, $AD_t^{-1}$ is a contraction and $\|D_t^{-1}\|\le t^{-1}$. Right multiplication of $M$ by $\mathrm{diag}(D_t^{-1},I)$ changes just the lower row family and the bulk. The [mixed bordered inequality](WardContactMixed.lean) now gives
$$
 |\det M|\le|\det D_t|\prod_i\|F_i\|_2\,\|F_iQD_t^{-1}\|_2.
$$
This explains the **single** square root of $|1-m|/t$ per row in [Estimate](WardContactEstimate.lean). Replacing each maximum by $(\sigma_j^{2p}+t^{2p})^{1/(2p)}$ gives the continuous weight used in the [physical comparison](physical.md). The inverse here belongs only to a strictly positive clip, including at $m=0$.
