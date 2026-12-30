# Squaring an ordered word

Use [the coefficient in U01](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean#L147-L181) with nonzero even matrix dimension $N$. It sums every permutation with its sign, puts the single rows first, then $s$ matrix pairs, then divides by $2^s s!$, where $k+2s=N$. Impossible degrees are zero. The left-source conversion contributes a sign whose square is one. All transposes in the algebra are bilinear.

## Equation rows

Let $A^T=-A$ and $T$ be an arbitrary $k$ by $N$ array. The first identity is

$$W(A,TA)^2=\det(TAT^T)\,\mathrm{Pf}(A)^2. \tag{1}$$

[The paired recurrence](WardGramForm.lean) is the fixed U02 insertion identity with the row order retained. In $G=TAT^T$ let the final two input indices be $l,d$. If the only potentially nonzero entry of column $d$ is $G_{ld}$, that recurrence reduces the word by the last pair with multiplier $G_{ld}$. On the determinant side [two successive cofactor expansions](WardGramLast.lean) give precisely $G_{ld}^2$, with the two signs canceling. The argument also works when the entire last column vanishes. [The deletion lemma](WardGramDrop.lean) identifies the remaining matrix and remaining word including the reindexing.

If a pivot is needed, exchange a nonzero entry of the last column into position $l$. A [determinant-one shear](WardGramShear.lean) replaces rows $i$ away from the final pair by $T_i-G_{id}T_l/G_{ld}$. [The pivot proof](WardGramPivot.lean) checks that all the prescribed entries vanish. A simultaneous row change multiplies the word by its determinant and the determinant of the Gram matrix by its determinant squared. [Undoing the change](WardGramChange.lean) proves (1) for the original word. [Two-step induction](WardGramIdentity.lean) starts at the empty and single words. This proof includes every $k$, even greater than $N$.

At $T=I$ the top word is $\det A$. [The vacuum square proof](WardGramPfaffian.lean) gives $\mathrm{Pf}(A)^2=\det A$, treating a singular matrix separately. [Block subtraction](WardGramBorder.lean) gives

$$\det\begin{pmatrix}A&(TA)^T\\TA&0\end{pmatrix}
 =\det A\det(TAT^T).$$

For a unit $A$, every $F=TA$ is covered. On a positive-density link configuration the actual matrix $A_m$ is a unit at every positive mass. Its entries, the determinant and the entire undivided ordered coefficient are continuous at zero mass. [The limit in the original operator](WardGramActual.lean) gives

$$W(A_m,F)^2=\det\begin{pmatrix}A_m&F^T\\F&0\end{pmatrix} \quad (m\geq0). \tag{2}$$

The weighted version also covers configurations outside the collar where the gauge density vanishes. At no point is a singular vacuum used as a denominator.

## Two different borders

Write $\mathcal B(A,X,Y)$ for the block matrix in (2) with lower left block $X$ and upper right block $Y^T$. For any contraction $A$,

$$|\det\mathcal B(A,X,Y)|\leq
 \prod_i \|X_i\|_2 \prod_j\|Y_j\|_2. \tag{3}$$

First [normalize rows](WardGramLength.lean) independently with zero-safe scaling. A singular block determinant already gives the estimate. Otherwise $X$ has a right inverse by [the block equations](WardGramBlock.lean). Hence $P=X^*(XX^*)^{-1}X$ is the orthogonal row-space projection of rank $k$. [The complementary energy](WardGramProject.lean) is $\|1-P\|_F^2=N-k$. Subtracting a multiple of the bottom rows changes $A$ to $A(1-P)$ without changing the determinant. The squared Frobenius norm of the full matrix is now at most $(N-k)+k+k=N+k$. [The trace estimate](WardGramEnergy.lean) bounds its absolute determinant by one using $x\leq \exp(x-1)$ on the eigenvalues of the Hermitian Gram matrix. [Restoring both row factors](WardGramPad.lean) proves (3). The result also holds for an empty border.

The [physical absolute estimate](WardGramAbsolute.lean) follows since $A_m$ is a convex combination of two unitaries for $0\leq m\leq1$. This controls the undivided word. Alone it gives no uniform bound after the gauge integration and division by the original vacuum. The [comparison argument](filter.md) preserves a useful part of that vacuum size.
