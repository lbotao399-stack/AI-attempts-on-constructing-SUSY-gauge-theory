# Source insertions on the intermediate October lattices

Use the sampled histories and the mass ranges of the [funded-calendar theorem](funded_october_clamped_sources.md). The terminal gauge field is integrated and its fermion is zero. The Gaussian contact must also be retained when inserting sources on any *intermediate* lattice. The following estimate controls the original nonlinear generating function for such insertions in a trace-norm neighborhood. It permits arbitrary bounded gauge dependence of the inserted rows.

Write $L_t$ for the product of the first $t$ fine-to-coarse factors, with $L_0=1$ and $L_j=L$. At each fixed gauge history, first hold the fine fermion fixed and integrate the intermediate fermions with the terminal fermion zero. For $1\le t<j$, the unconditioned Gaussian mean on level $t$ is $L_t^{-1/2}Q_{L_t}$ applied to the fine field and the contact is $c_{L_t}C_t^{-1}$, with $C_t$ the unitary charge matrix. Stripping the sitewise charge from the formulas, the cross contact of levels $t$ and $j$ is
$$
 c_{L_t}(Q_j\cdots Q_{t+1})^\dagger\sqrt{L_t/L}.
$$
These identities follow by composing the [normalized one-step Gaussian transforms][composition]. Equivalently the transformations express each level as its transported fine field plus a linear combination of independent Grassmann Gaussians with positive spin-trivial contacts $I/\ell_i$. Every block commutes with the transported spin charge. The ordinary positive contact matrices can consequently be used in the square completion before reattaching the charge. On fixing the terminal fermion at zero the intermediate contact is the Schur complement of $c_L$ in this positive matrix. It is positive and is bounded above by the unrestricted intermediate contact. The mean map from the fine field to level $t$ becomes
$$
 L_t^{-1/2}Q_{L_t}
 -c_{L_t}(Q_j\cdots Q_{t+1})^\dagger\sqrt{L_t/L}\ c_L^{-1}L^{-1/2}Q_L .
$$
The completion leaves precisely the determinant and clamped fine matrix used in the funded theorem. Because $\|c_{L_t}\|\le1/2$, $\|c_L^{-1}\|\le\ell_j$ and $L/L_t\ge\ell_j$, the displayed map has norm at most $3/(2\sqrt{L_t})$. For sources anywhere on layers $s,\ldots,j-1$, its direct-sum norm squared is at most $27/(8L_s)$ since the ratios are at least three. The same bound holds for $s=0$ on adjoining the identity fine mean and zero fine fluctuation.

The unrestricted intermediate fluctuations are obtained from the independent increments by a triangular linear transformation. The weighted shift sending layer $t-1$ to $t$ by $Q_t/\sqrt{\ell_t}$ has norm at most $1/\sqrt3$. The innovation contacts have norm at most $1/3$. Hence the entire unrestricted intermediate contact, and also its terminal Schur complement and every restriction, have operator norm at most $b=[3(1-1/\sqrt3)^2]^{-1}$. This inequality holds for every gauge history without an inverse of the original Dirac matrix.

**Complete source coefficients.** Let the $2q$ complex source rows form a Hermitian-orthonormal frame; the Majorana contractions use the ordinary transpose. Take the frame on layers $s,\ldots,j-1$. In the terminally clamped integral take the supremum over these frames *before* gauge integration. To compute the value on a frame, choose $2k$ rows to act through the conditional mean on the fine source tensor. The other $2(q-k)$ rows contract through the conditional contact with its original charge. The restricted Pfaffian of that contact has absolute value at most $b^{q-k}$ by the determinant square identity. The exterior product of the $2k$ transported rows costs at most $[27/(8L_s)]^k$ against the original clamped fine comass. The statement also holds pointwise when some row projections vanish, and when the fine Pfaffian vanishes, by the polynomial Gaussian identity. Summing over subsets and using the integrated fine estimates bounds the integrated full comass divided by the signed clamped partition by
$$
 (1+C\lambda)\sum_{\substack{0\le k\le q\\\mathrm{source\ pairs}}}
 \binom{2q}{2k}b^{q-k}\left(\frac{27}{8gL_s}\right)^k
 \le (1+C\lambda)\left(\sqrt b+\sqrt{\frac{27}{8gL_s}}\right)^{2q}.
$$
Here $\lambda$ is the exponentially small error from the corresponding funded mass window. This is a bound on the genuine simultaneous fine and intermediate source coefficients under the original integrated gauge transitions; the intermediate contact and all signs in the underlying coefficients are retained. In particular every layer with $gL_s\ge1$ admits a cutoff-, depth- and volume-independent bound per pair, including sources distributed over all later intermediate layers.

**The connected generating function.** Add any complex skew two-form $B$ on these rows to the original Gaussian action, with the same factor $1/2$ as in the fine action. Write $Z(B)$ for the resulting signed clamped partition. $B$ may depend measurably on the sampled gauge history. Use the supremum over histories of its trace norm (the sum of its singular values), denoted by $\|B\|_1$. A unitary skew decomposition writes $B$ as elementary pairs on an orthonormal frame, with pair coefficients whose absolute values sum to at most $\|B\|_1/2$. The sum of products from any $q$ distinct pairs is bounded by $(\|B\|_1/2)^q/q!$. The preceding comass bound was taken inside the integral. With $h_s=(\sqrt b+\sqrt{27/(8gL_s)})^{-2}$ this gives
$$
\left|\frac{Z(B)}{Z(0)}-1\right|
 \le(1+C\lambda)\big[\exp(\|B\|_1/(2h_s))-1\big].
$$
For all sufficiently large cutoffs $1+C\lambda\le3/2$. Throughout $\|B\|_1\le2h_s\log(4/3)$ the right side is at most $1/2$. The logarithm with value zero at the origin is holomorphic and has modulus at most $\log2$, by its convergent scalar power series. For any $n$ nonzero prescribed skew insertions fixed as their amplitudes vary, $B_1,\ldots,B_n$, Cauchy's formula in their complex amplitudes, on the polydisk of radii $2h_s\log(4/3)/(n\|B_i\|_1)$, bounds the mixed first derivative by
$$
 \log2\,\left[\frac{n}{2h_s\log(4/3)}\right]^n
 \prod_{i=1}^{n}\|B_i\|_1 .
$$
This controls connected fermion bilinears, including sums of bilinears of bounded total trace norm. A bound for gauge-local connected activities with extensive sources, a positive normalized Ward denominator and identification of the interacting mass require further estimates.

[composition]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md

[Independent AI scope review](october_retained_history_review.md)
