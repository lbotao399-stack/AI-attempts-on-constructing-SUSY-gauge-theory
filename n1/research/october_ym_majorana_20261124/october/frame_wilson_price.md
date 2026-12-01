# Wilson price of the links in the actual October frame

Issue 85. OpenAI Codex for Li Botao, input `631d2c14e08846b3c3264005c11ed463d05e5c73`. In the fundamental $SU(2)$ representation, a group element is a unit quaternion, its chord distance to another element is their Euclidean distance, and its price relative to that element is half the squared distance. Let $d=2R+1$ be the side of an October patch, $F$ the sum of its internal Wilson plaquette prices and $E(h)$ the sum of internal positive link prices after transformation by the frame $h$. On every fine field, for the exhibited October cutoffs $\mathrm{axial\_factor}=16$, $\mathrm{frame\_cut}\le1/(4\sqrt2)$,
$$
 \mathbb E_{\mathrm{frameMass}}E(h)
 \le \frac{224d^2}{3(31d^2+1)}\,
          \frac{F}{2\sin^2(\pi/(2d))}.                                  \tag{1}
$$
The numerical constant is explicit for both original branches. [Original price and chord](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L112-L128) · [Applicable cutoffs](../wilson/averaged_gap/projective_flat_review.md) · [Frame and its score](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L102-L156)

**Axial branch.** Along a row of $d$ sites write $v_x$ for the partial sum of the nonnegative plaquette chords on that row, starting at zero. The sum across the interval between $x$ and the root coordinate $r$ is $|v_x-v_r|$. If $\bar v$ is the uniform row mean, then
$$
 \frac1d\sum_{r,x\;\mathrm{row\ sites}}(v_x-v_r)^2
 =2\sum_{x\;\mathrm{row\ sites}}(v_x-\bar v)^2
 \le \frac{1}{2\sin^2(\pi/(2d))}
              \sum_{\substack{1\le s<d\\\mathrm{row\ edges}}}(v_s-v_{s-1})^2 .
$$
The last sum runs over the internal row edges. The path graph Laplacian with end degrees one has modes $\cos[k\pi(x+1/2)/d]$, $0\le k<d$, and eigenvalues $4\sin^2(k\pi/(2d))$. Substitution checks the two boundary rows, and cosine orthogonality gives all $d$ modes.

Write $C_d=1/[2\sin^2(\pi/(2d))]$. For an $i$-edge the ordered-path interchange charges one strip for each later axis. By Cauchy–Schwarz, its squared chord is at most the number of later axes times the sum of their squared strip lengths. The free coordinates in the [root and edge count](axial_root_average.md) cancel with the uniform root denominator; the last display bounds each strip, summed over internal starting edges and averaged over roots, by $C_d$ times its oriented face square sum. A given plaquette is charged by the earlier of its axes. Across the uniform orders its earlier axis is in position 1, 2 or 3 with probabilities $3/6,2/6,1/6$. The mean number of later axes is $(9+4+1)/6=7/3$. Dividing chords squared by two gives
$$
 \mathbb E_{r,o}E(\mathrm{axial})\le(7/3)C_d F .
$$
Conditioning on the original eligible set costs at most $32d^2/(31d^2+1)$ by the root count. Center normalization is a common rotation. This proves (1) on the fallback branch.

**Minimizing branch.** Denote by $T(x,y,o)$ transport along the ordered path from $x$ to $y$. Let $h$ be the centered score minimizer. Left multiplication by a common unit quaternion preserves its score, so one may vary a single site freely and then recenter. Reversing endpoints and order inverts the transport. At a chosen $x$ the nonconstant part of the one-site score is therefore minimized by maximizing the Euclidean inner product of $h_x$ with the sum of $h_yT(x,y,o)^{-1}$ over $y\ne x,o$. The $y=x$ contribution to the full mean is $h_x/d^4$. Thus, even when the off-diagonal sum vanishes,
$$
 \mathbb E_{y,o}\,h_yT(x,y,o)^{-1}=\rho_x h_x,\qquad \rho_x\ge d^{-4}. \tag{2}
$$

Use one center-rooted axial frame $A$ from the definition of $\mathrm{usesMin}$, and let $e=\mathrm{frame\_cut}$. Every path $A_xT(x,y,o)A_y^{-1}$ is within $e$ of the identity. The flat trial in these coordinates gives $\mathrm{score}(h)\le\mathrm{score}(A)\le e^2/2$. Put $u_x=h_xA_x^{-1}$ and let $\bar u$ be its uniform mean. The triangle inequality in the mean square over $x,y,o$ now gives
$$
 2(1-|\bar u|^2)=\mathbb E_{x,y}|u_x-u_y|^2\le4e^2.
$$
For each fixed $x$, right multiplication of (2) by $A_x^{-1}$ expresses its left side as the mean of unit vectors within $e$ of $u_y$. Against the unit direction $\bar u/|\bar u|$ their mean squared distance is at most $(e+\sqrt{2(1-|\bar u|)})^2$. Since $|\bar u|\ge\sqrt{1-2e^2}\ge15/16$, we have $\sqrt{2(1-|\bar u|)}\le2e/\sqrt{1+|\bar u|}\le3e/2$. Taking the component in that unit direction gives $\rho_x\ge1-25e^2/8\ge231/256>9/10$.

For an internal $i$-edge, subtract (2) for its endpoints after transporting the first mean by $U_i(x)$. The squared norm of the difference is
$$
 (\rho_x-\rho_{x+i})^2+\rho_x\rho_{x+i}|h_xU_i(x)-h_{x+i}|^2 .            \tag{3}
$$
On the left of (2) the factor $h_y$ cancels from the norm of the difference of its two summands. Its bound is the sum of the same axial strip lengths with root $y$ and reverse order. For each $j\ne i$ the strip occurs in half of all orders. Square the sum of the three averaged strip lengths, costing a factor three. Cauchy–Schwarz on each order event gives a factor $1/2$ before the expectation of its squared strip length times its indicator. Summing over $x$ gives at most $C_d/2$ times the $i,j$ face square sum for this latter expectation. A face can occur for either choice of the output edge direction. Therefore
$$
 \sum_{(x,i)\;\mathrm{internal\ edges}}\rho_x\rho_{x+i}
       \,\mathrm{price}\big(h_xU_i(x)h_{x+i}^{-1}\big)\le\tfrac32 C_d F,
 \qquad E(h)\le\tfrac{50}{27} C_d F.
$$
This is smaller than the right side of (1). The group-valued minimizer is deterministic on this branch. [Independent derivation, improved finite-side constant and scaling test](axial_root_average_review.md)
