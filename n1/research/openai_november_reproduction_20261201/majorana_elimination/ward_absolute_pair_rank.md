# Absolute weight of the complete two-history Ward determinant

Wilson–Majorana B08, [Issue 107][issue], input [aa20976c][input]. At $m=-1/2592$, $N=3t\ge36$ and $\beta=4\log N$, use the undivided cofactor rows and pure Wilson probability $\mu$. The same argument applies at every fixed bare mass in the cap. The November [QCD transported mark][qcd] includes the original run density and the [chiral normalized functional][su5] fixes the unit reading. The physical numerator $P$ and denominator $\widehat\delta$ each require two independent histories. Write $K(U,V)$ for their exchange-symmetrized numerator kernel, denominator kernel or the contrast $P-b\widehat\delta$ with real given $b$, in pure Wilson units. Indeed the integrated contrast is $\det(\tau,s+b c)$ for the integrated mixing, supercurrent and mass columns $\tau,s,c$. Polarizing the determinant of the two column vectors gives at most four products of one-history real functions. Thus the integral operator of $K$ has rank $r\le4$ independent of the cutoff.

Let $A(U)=\int |K(U,V)|\,d\mu(V)$ and $M=\int A\,d\mu$. When $M=0$ the signed integral vanishes. For $M>0$ put $\gamma=\iint K\,d\mu^2/M$. A negative lower-endpoint numerator is exactly $\gamma<0$ for its kernel, since the physical vacuum normalization enters squared.

**Independent marginals.** Sample $U,V$ independently from the probability with density $A/M$ relative to $\mu$. Their signed reading in total-variation units is $MK(U,V)/(A(U)A(V))$, with mean $\gamma$. Its second moment satisfies
$$
 1\le S=\iint_{A(U)A(V)>0}\frac{K(U,V)^2}{A(U)A(V)}\,d\mu(U)d\mu(V)\le r. \tag{1}
$$
The lower bound follows since the mean of the absolute reading is one. The absolute two-field law $|K|d\mu^2/M$ therefore has chi-squared divergence $S-1\le3$ from the product of its marginals.

For the upper bound take the operator with kernel $K(U,V)/\sqrt{A(U)A(V)}$, restricted in both arguments to $A\ge e$ for $e>0$. Its rank is at most $r$ by multiplication on the left and right by the bounded cutoff factors. Its norm is at most one. In fact Cauchy–Schwarz in the measure $|K(U,V)|d\mu(V)$ bounds the squared output at $U$ by $\int_{A(V)\ge e}|K(U,V)|\,|v(V)|^2/A(V)\,d\mu(V)$ for an input $v$. Integrating in $U$ gives $\|v\|_2^2$ as an upper bound by symmetry of $K$. The sum of squared singular values is at most $r$. Let $e$ decrease to zero and use monotone convergence. The bound is sharp for the unrestricted algebra of two-by-two determinants, as the [four-matrix replay](check_ward_absolute_pair_rank.py) shows.

The absolute conditional first moment of the reading (expectation of its magnitude at fixed $U$ or $V$) is exactly one. For two independent groups of $n$ fields, average the signed reading over their $n^2$ cross pairs. Disjoint pairs are independent and each shared-index covariance equals the associated conditional-mean variance. Its variance is consequently bounded by
$$
 \frac{r+2(n-1)-(2n-1)\gamma^2}{n^2}.
$$
Evaluation with these particular marginals requires the integrals $A(U)$.

**Sampling with one-history integrals.** A finite sum of products also gives an explicit density with a near-minimal second moment. In the first-history span use the [unit basis maximizing the coefficient determinant](joint_mass_ward_proposal.md). Write $K=\sum_{i\;{\rm basis}} f_i(U)g_i(V)$. Then $\|f_i\|_1=1$ and $|g_i(V)|\le A(V)$ by the coefficient inequality. The density proportional to $\sum_i|f_i(U)||g_i(V)|$ dominates $|K|$ before normalization. Its integral is at most $rM$, so accepting with the ratio of $|K|$ to that envelope gives an exact pair with at most $r$ trials in expectation.

The following refinement works even using the original four products directly. Write $t(U)=\sum_{i\;{\rm products}}|f_i(U)|$ and $x_i=f_i(U)/t(U)$ where $t>0$. For integer $k\ge1$ and grid nodes $z\in\{-k,\ldots,k\}^{r'}$, where $r'\le4$ is the number of chosen products, use the one-coordinate interpolation weights
$$
 \lambda_z(x)=\prod_{i\;{\rm coordinates}}\max(0,1-|kx_i-z_i|).
$$
They sum to one and interpolate every coordinate exactly. Consequently
$$
 K(U,V)=\sum_{z\;{\rm grid\ nodes}}
 \big[t(U)\lambda_z(x(U))\big]\,
 \left[\sum_{i\;{\rm coordinates}}(z_i/k)g_i(V)\right].                   \tag{2}
$$
Set the first bracket to zero at $t=0$, which preserves continuity. Replace the second bracket in (2) by its absolute value to obtain the pointwise envelope $H_k$. Its integral $B_k$ is the sum of the products of the two individual bracket norms. Since $|x_i-z_i/k|\le1/k$ for every active vertex,
$$
 M\le B_k\le M+\frac{\|t\|_1}{k}\sum_{i\;{\rm products}}\|g_i\|_1.         \tag{3}
$$
Indeed compare each active absolute bracket with $|K|/t$ and average with the interpolation weights. Choose $k$ until the explicit correction in (3) is strictly below $\epsilon B_k/(1+\epsilon)$ for a prescribed $\epsilon>0$. This terminates for $M>0$ and certifies $B_k<(1+\epsilon)M$. All integrals used in the certificate depend on one history alone. The bracket functions are continuous computable functions of compact links. In particular the first bracket as a function of the cofactor coordinates extends continuously across $t=0$ with modulus there bounded by $t$. Compact subdivision or polynomial approximation with a certified modulus, followed by the [Wilson–Haar cubature](running_stiffness_ward_cubature.md), gives refining enclosures. With the unit maximizing basis the explicit correction is at most $r^2M/k$. A basis within a factor $1+\eta$ of the maximum adds the same factor to this correction.

Choose a grid node with probability equal to its two bracket norms multiplied together and divided by $B_k$. Draw one field independently from each of the corresponding normalized absolute brackets. This gives joint density $H_k/B_k$. A categorical draw with computable weights can compare a uniform variate to refining cumulative-sum enclosures, terminating almost surely. The selected positive components admit ordinary bounded rejection on the compact field space. On each proposed pair return $B_k K/H_k$, taking zero off its support. Its mean is the original signed integral and its second moment is at most $B_k M\le(1+\epsilon)M^2$. Alternatively, accept with probability $|K|/H_k$ and record its sign. The sign has mean exactly $\gamma$ and variance $1-\gamma^2$, with expected proposal count at most $1+\epsilon$ per accepted pair. The component selection and one-history sampling can be expensive. A relative error in the signed integral still requires a bound on $|\gamma|$.

**Archived lower-endpoint readings.** Take the 78 recorded fields, with the same four origins, interval errors and equal weights within each class as in the [physical row replay](ward_weight_sign.md). Use ordered pairs with replacement. For the original numerator, the two quantities in (1) and its preceding definition satisfy

| Period and classes | $10^6\gamma$ | $10^6S$ |
|---|---:|---:|
| 36, eight seed means | $[-815427,-815419]$ | $[1012352,1012412]$ |
| 42, six seed means | $[641904,641956]$ | $[1286416,1286691]$ |
| 48, eight checkpoints | $[997404,997422]$ | $[1186421,1187240]$ |
| 48, four seed means | $1000000$ | $[1155864,1156513]$ |

For each class kernel, $\gamma$ is nondecreasing in each signed entry. In the discrete formula for $S$, each term is $x^2/[(x+a)(x+b)]$ for entry magnitude $x$ and the remaining row and column sums $a,b$. This increases with $x$ and decreases with $a,b$. The checker also encloses the denominator and the two contrasts $P\pm\widehat\delta/N$. The absolute value here is taken after class averaging. The full equilibrium numerator and the admissible critical mass are open.

[Exact checker and numeric outputs](check_ward_absolute_pair_rank.py). Li Botao, human operator. OpenAI Codex calculation. Distinct internal OpenAI Codex reviewer `transfer_review` checked the rank bound, its sharp algebra example and the one-history envelope, and supplied the multilinear interpolation. Reviewer `scope_review` independently enclosed all sixteen measured contrasts including the field-ball margin.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/aa20976c839f8b1f0c8ca0bf47293bef52118f80
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean#L22-L29
