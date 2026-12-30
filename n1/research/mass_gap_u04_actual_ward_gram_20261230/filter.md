# What to charge to a small singular value

All estimates are pointwise until the final paragraph. The underlying law and the ordered numerator always use the given mass $m\geq0$.

## Comparison with a fixed matrix

Suppose $B$ is invertible and $\|Av\|_2\leq\|Bv\|_2$ for all columns. The code uses the equivalent consequence for every matrix of columns, in Frobenius energy. Multiply the first $N$ columns of [the bordered determinant](determinant.md) by $B^{-1}$. Its top left block is a contraction, and its two borders are now $FB^{-1}$ and $F^T$. [The determinant comparison](WardGramCompare.lean) and [the ordered square](WardGramReference.lean) give

$$|W(A,F)| \leq |\det B|^{1/2}
 \prod_j \big(\|F_j\|_2\,\|F_j B^{-1}\|_2\big)^{1/2}. \tag{1}$$

An alternative [equation-row estimate](WardGramRelative.lean) needs no inverse if $F=TA$ is given explicitly. It uses $|\mathrm{Pf}(A)|$ and the same product with $T_j$ as the lift of $F_j$.

For the U01 overlap matrix write $P$ for ordered charge and $Q$ for ordered charge times the Wilson polar factor. [Both are unitary on the admitted support](WardGramPencil.lean) and

$$A_m=\frac{1+m}{2}P+\frac{1-m}{2}Q,\qquad
 A_m^*A_m=I-\frac{1-m^2}{4}(P-Q)^*(P-Q).$$

The [normal matrix](WardGramNormal.lean) and [energy comparison](WardGramMonotone.lean) imply that $A_t$ dominates $A_m$ for $t\ge m$. For $0<t\leq1$ its inverse norm is at most $1/t$. This gives [a positive-mass estimate](WardGramTransfer.lean) with the vacuum at $t$. Replacing all the modes by this massive reference can be costly at high frequency. We can instead choose $B$ as follows.

## Clipped comparison

Use a finite singular system $A^*A=V\operatorname{diag}(\sigma_i^2)V^*$ and set

$$B=\operatorname{diag}(\max(t,\sigma_i))V^*,\qquad t>0.$$

[Domination](WardGramClip.lean), [the inverse bound and its volume](WardGramClipInv.lean) give the first inequality below. For integer $p>0$ the scalar majorant in the second is [a polynomial determinant followed by one real power](WardGramPressure.lean).

$$\begin{aligned}
 |W(A,F)| &\leq
 \left(\prod_i\max(t,\sigma_i)\right)^{1/2}
 \prod_j \frac{\|F_j\|_2}{\sqrt t}\\
 &\leq \rho_t \prod_j\frac{\|F_j\|_2}{\sqrt t},\\
 \rho_t&=\left|\det\left((A^*A)^p+t^{2p}I\right)\right|^{1/(4p)}.
\end{aligned}$$

See [`cut_word` and `soft_word`](WardGramSoft.lean). At $\sigma_i=t$ both clipped bounds are well-defined. The hard clip gives an equality case in the [saturated toron test](free.md). The smooth choice avoids any need for a measurable ordering of eigenvectors. For a unit singular value the logarithm of its soft cost is at most $t^{2p}/(4p)$. The high modes of order one therefore cost $O(n^4t^{2p})$ on side $n$. This observation alone says nothing about the intermediate band.

## Physical smear and integration

The physical U01 row is $F_j=a^2\sqrt{a}\,f_j$. At $t=a$ the row charge is exactly
$\|F_j\|_2/\sqrt a=(a^4\sum_i|f_j(i)|^2)^{1/2}$. [The slot-order proof](WardGramPhysical.lean) includes every color and spin component.

Take a continuous family of such arrays on configurations, with product charge bounded by $b$ on positive gauge density. [The gauge inequality](WardGramIntegral.lean) gives
$|\mathrm{numerator}|\le bZ_a$. The weighted word is integrable by the original U01 theorem. The [weighted scalar](WardGramWeight.lean) is continuous also where the Wilson extension is used, because the gauge factor there vanishes. The [next estimate](profile.md) concerns the ratio of this single scalar to the true denominator.
