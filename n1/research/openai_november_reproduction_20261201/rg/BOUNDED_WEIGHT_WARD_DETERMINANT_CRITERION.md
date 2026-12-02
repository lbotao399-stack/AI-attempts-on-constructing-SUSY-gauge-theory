# Exact bounded shared-weight robustness test for the one-history determinant

In [the one-history Ward moment criterion](../majorana_elimination/single_history_ward_moments.md), write \(A=\mathbb E X\) for the actual fixed finite response matrix in the chosen base measure and assume it is invertible. Suppose only that a common reweighting satisfies \(1\le r\le b<\infty\). Real weights rescale the determinant by a positive overall factor, so set \(r=(1+b)(1+\eta t)/2,\ |t|\le1,\ \eta=(b-1)/(b+1)\). For a nonzero real vector \(v\), the set \(\{\mathbb E[tXv]:|t|\le1\}\) is compact, convex and symmetric by weak-star compactness of the \(L^\infty\) ball and integrability of the entries of \(X\). Its support function at \(l\) is \(\mathbb E|l^\mathsf{T}Xv|\). Thus the determinant keeps its original nonzero sign for *all* such weights if and only if
\[
 \text{for each }v\ne0\text{ there is }l
 \text{ with }|l^\mathsf{T}Av|>\eta\,\mathbb E|l^\mathsf{T}Xv|.
\]
Indeed separation excludes \(-Av\) from the set of possible \(\eta\mathbb E[t Xv]\). Conversely if it is inside for any \(v\), some admissible weight gives a zero determinant. If nonsingularity holds for all weights, sign cannot change on their convex parameter space. For a *specific* physical weight this is only a sufficient test for its sign.

Using Cauchy on the right recovers the variance version since \(\eta^2/(1-\eta^2)=(b-1)^2/(4b)\). The improvement can be strict: \(X=\operatorname{diag}(Y,-1)\) with \(Y=1\) of probability \(p\in(0,\eta^2]\) and \(0\) otherwise keeps negative determinant for every positive weight, whereas the variance-only test fails at \(v=(1,0)\). The sharper test requires certification of absolute first moments (or sufficiently tight bounds on them). It does not compute these moments in the physical integral, establish the interacting endpoint sign, or change the score.
