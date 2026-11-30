# Six-clover inverse moments and the two point-source sign parts

Independent check of [the inverse-moment proof](six_clover_inverse_moments.md), blob `67f6a42ecae332c71d8ec118a563d4c5fc2c4ed0`. Keep its period, set, mass and absolute-mark hypotheses.

For five selected rows of the real matrix $A$, let $c$ be their signed six-component cofactor column. Its squared length is their Gram determinant. Appending row $i$ gives squared determinant $|(Ac)_i|^2$, including zero for a repeated row. Consequently the sum of $\|Ac\|^2$ over the five-row subsets equals six times the sum of the six-row squared determinants. The sum of $\|c\|^2$ equals the sum of the five-coordinate principal minors of $A^T A$. At full rank their ratio is $6/\operatorname{tr}((A^TA)^{-1})$. At deficient rank a basis of the row space has at most five rows and its orthogonal complement has zero residual. Exact rational tests on eight matrices with six columns, six to nine rows and ranks four to six verified all 538 five-row subsets and 323 six-row subsets, including repeated rows.

**Eliminating every undetermined site.** Fix a candidate row set and condition outside its remaining target bonds after partitioning by its largest plane coefficient. The choice of unit normal uses only the determining sites. For each remaining site, let $X$ denote its squared three-color residual in that direction. At fixed exterior the [one-link estimate (3)](signed_six_clover_sheet.md) bounds the mass with $X\le t$ by $C_0t$ times the full conditional mass. Enlarge $C_0$ so the trivial bound covers all $t$ above the original small-radius range. Since
$$
 e^{-uX}=\int_X^\infty u e^{-ut}\,dt,\qquad
 \int_0^\infty u e^{-ut}C_0t\,dt=C_0/u,
$$
the same one-link integral with insertion $e^{-uX}$ is at most $C_0/u$ times its unrestricted value. Each other residual omits this bond. Fubini peels these factors from the original absolute mark at every step, even on exteriors of zero mass.

If the least eigenvalue of the six-plane Gram $H_S$ is at most $s$, one candidate has total squared residual at most $486ks$, where $k$ is the number of retained sites. For a fixed candidate touching $h\le5$ sites, the sum on the remaining sites is then at most $486ks$. With $u=(486s)^{-1}$ its mass is bounded by $e^k(486 C_0s)^{k-h}$ times the full mass. There are at most $36(1+3k)^5$ candidate and plane choices. For $k\ge20$ their number times $e^k$ has a bounded $(k-5)$th root. Thus for the source's normalized absolute mark $\nu$ there is a common $C$ such that
$$
 \nu\{\lambda_{\min}(H_S)\le s\}\le (Cs)^{k-5},\quad 0<s\le C^{-1},
 \qquad
 \mathbb E_\nu\|H_S^{-1}\|^q\le C^q\frac{k-5}{k-5-q},
 \quad 0<q<k-5.
$$
The second inequality follows by integrating the tail from $C$ to infinity. The constants are uniform for every real mass at these fixed sets. This also verifies the weaker exponent and range of the reviewed statement.

**Separate signs at the original point source.** For $3\mid N$, $N\ge36$, take $K$ to be either real symmetrized two-history fitting kernel with its fixed point source at the physical Ward cut. The two source-star orbit sums of $K$ each vanish with the other star fixed. In each orbit the Wilson maximum divided by its minimum is at most $e^{32\beta}$, since two star elements differ on sixteen plaquettes. Centering each weight by the harmonic mean of its extremes bounds the modulus of the signed integral by $\tanh^2(16\beta)$ times its absolute integral. This uses the center invariance of the original adjoint Berezin coefficients at any real mass. [Pinned source-star proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/absolute_weight.md)

Accordingly each $K_\pm=\max(\pm K,0)$ carries at least $1/[2\cosh^2(16\beta)]$ of its own kernel's absolute integral. When that integral is positive, normalize each sign to its probability $\nu_\pm$. Put $H_S$ on either history. For $0<s\le C^{-1}$ and $0<q<k-5$,
$$
 \nu_\pm\{\lambda_{\min}(H_S)\le s\}\le
 \min\{1,2\cosh^2(16\beta)(Cs)^{k-5}\},
 \qquad
 \mathbb E_{\nu_\pm}\|H_S^{-1}\|^q
 \le C^q [2\cosh^2(16\beta)]^{q/(k-5)}\frac{k-5}{k-5-q}.
$$
For the moment estimate split the inverse-norm tail at $C[2\cosh^2(16\beta)]^{1/(k-5)}$. At $s=1/(2C)$ a full time sheet excludes at most $2\cosh^2(16\beta)2^{5-(N/3)^3}$ of either sign. Both fixed-source signs therefore survive the floor at $\beta=4\log N$ for all sufficiently large admitted periods whenever the absolute kernel integral is positive. Determining their integrated difference remains open.
