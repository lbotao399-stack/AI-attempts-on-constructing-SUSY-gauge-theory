# Comparing two positive samplers at the fixed negative Ward endpoint

Wilson–Majorana B08/C14, [Issue 107][issue]. Human operator Li Botao. OpenAI Codex calculation. Keep the complete [November massive-QCD marked shear][qcd] and the partition in the [SU(5) marked reading][su5]. Take $N\ge36$, $3\mid N$, $V=N^4$, $\beta=4\log N$ and the original thermal mass $m=-d$, $0<d_0\le d\le1/2592$. This includes the declared lower endpoint at $d=1/2592$.

Use the [regular reference][reference] with its original smooth adjoint-curvature mask, support $S$, sitewise scalar $P=JJ^\dagger\succeq0$, Hermitian $H=\gamma_5D_m$ and $G=H+iP$. The uniform singular floor of $G$ is $g=d/[4(10+V_{\max})]$, with $V_{\max}$ the curvature bound in the [fixed-mass reduction][reduction]. The regular reference magnitude is $|p_*|=|\det G|^{1/2}$. Write $H_g$ for the product of $\max(g,|\lambda|)$ with one factor for every original Majorana eigenvalue pair of $H$. Then on **every** configuration,
$$
 1\le\frac{|p_*|}{H_g}\le(10/g)^{6|S|}.                                \tag{1}
$$

Indeed take an isometry onto eigenvectors for the $j$ largest absolute eigenvalues of $H$. Write $H_j,P_j$ for the two Hermitian compressions, with $P_j\succeq0$. If $H_j$ is invertible, then
$$
 \frac{|\det(H_j+iP_j)|}{|\det H_j|}
 =|\det(I+i P_j^{1/2}H_j^{-1}P_j^{1/2})|\ge1.
$$
The last matrix is the identity plus $i$ times a Hermitian matrix. If $H_j$ is singular the determinant lower bound holds directly. The modulus of the determinant of the compression of $G$ is at most the product of its $j$ largest singular values by the exterior-power norm. Hence those $j$ singular values dominate the product of the $j$ largest $|\lambda|$ of $H$ for **every** $j$. Choose $j$ to count $|\lambda|>g$ with complex multiplicity. All other singular values of $G$ are at least $g$. Taking square roots proves the lower bound, including $j=0$. For the upper bound the singular-value counting functions of $G$ and $H$ differ by at most $\operatorname{rank}P\le12|S|$ by the singular-value min-max principle. Integrate their difference against $dx/x$ on $[g,10]$ and divide by two. Both operator norms are at most ten. This proves (1). A diagonal physical zero pair tilted by exactly $ig$ with every other pair unchanged and above $g$ gives equality on the lower side.

Let $Z_*$ and $Z_{H_g}$ integrate these respective weights with the original Wilson gauge density. The [active-site bound (2)][reference] gives $\mathbb E_*|S|\le C_{d_0} V/\beta^2$ under the normalized $|p_*|$ law. Jensen's inequality and (1) give
$$
 0\le\log\frac{Z_*}{Z_{H_g}}
 =-\log\mathbb E_*\frac{H_g}{|p_*|}
 \le \mathbb E_*\log\frac{|p_*|}{H_g}
 \le 6\log(10/g)\,\mathbb E_*|S|
 \le C_{d_0}\frac{V}{\beta^2}.                                         \tag{2}
$$
The normalized density of the clipped law relative to the regular law is thus at most $\exp(C_{d_0}V/\beta^2)$. Also their relative entropies in both directions are at most $C_{d_0}V/\beta^2$. In the regular-to-clipped direction subtract (2)'s log partition ratio from the expectation of the log weight ratio. In the reverse direction the pointwise log weight ratio is nonpositive and (2) bounds the partition term.

For every $2l$ orthonormal marked rows $R$ let $p_R$ be their original signed, undivided coefficient, including its polynomial value at a singular field. The complementary singular-product bound gives the single deterministic envelope
$$
 \max_{0\le l\le6V}\sup_{RR^\dagger=I_{2l}}g^l|p_R|/|p_*|\le H_g/|p_*|\le1.
$$
It holds for the vacuum, all saturated coefficients and field-dependent orthonormal tests. The earlier [odd-source estimate][odd] gives spatial decay for separated odd regions. For the B08 sign both independent gauge histories use the same positive reference and the exact original signed cofactor. Equation (2) bounds only the change from the regular to the clipped positive partition. The [fixed-endpoint normalization lower bound][cost] against the absolute physical Pfaffian and the unresolved integrated Ward margin still apply.

At this fixed $d_0$ a finite-range real action can sample this same hierarchy with arbitrarily small uniform *multiplicative* change in its common positive units. Green's function solves are unnecessary for its **sampling weight**. Apply the Chebyshev logarithm series of the [angular calculation][log] on $[g^2,100]$ to $G^\dagger G$. Use $\rho=(10-g)/(10+g)$ and degree $n=\lceil(10/g)(\beta^2+\log(12V))\rceil$. The omitted uniform scalar tail is at most $2\rho^{n+1}/((n+1)(1-\rho))$. Since $\log\rho\le -g/5$, the error in $\tfrac14\operatorname{Tr}\log(G^\dagger G)=\log|p_*|$ is at most $C_{d_0}e^{-2\beta^2}$, also at physical zeros. The finite trace polynomial sums gauge-invariant site terms of radius at most $2n$ plus the fixed mask radius. Its exponential bounds $H_g$ from below up to $\exp(-C_{d_0}e^{-2\beta^2})$. All the displayed common-unit envelopes and relative partition bounds transfer with that explicit logarithmic error. The [sparse bordered Pfaffian][reduction] still evaluates the physical marks with their original signs.

[Exact determinant and zero-pair checks](check_tilted_clipped_endpoint.py). Distinct internal OpenAI Codex reviewer `transfer_review` checked the singular-product domination and supplied the compression proof and the expectation estimate (2).

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[reference]: regular_reference_ward_moments.md
[reduction]: sparse_wilson_majorana_endpoint.md
[odd]: saturated_odd_source_locality.md
[cost]: curvature_reference_normalization_cost.md
[log]: local_positive_gauge_action.md
