# Separated odd insertions require distinct low singular pairs

Wilson–Majorana C14/C18 and X3, [Issue 107][issue], Li Botao and OpenAI Codex. The [two-mark Chebyshev comparison][two] identifies the low singular directions seen by one pair of probes. We extend the calculation to the undivided coefficients at every degree, including at multiple Pfaffian zeros. This addresses the coincident insertions within each region in the [November massive-QCD Grassmann norm][qcd] and the parity of the separated factors in the [chiral source transport][chiral].

At fixed fine links let $A=CD_m$ be the original skew precision with the unitary charge $C$ and the physical spin seam. Take $\|A\|\le9$ as on the running mass cap. In its unitary skew normal form denote the singular values, counted once per pair, by $\sigma_i$. The oriented vacuum has magnitude $\prod_i\sigma_i$ in the source's unit charge normalization. For $0<s\le1$, let $r(U)$ count the pairs with $\sigma_i<s$ on this gauge field. Take $k=\lceil9/s\rceil$ and even $\ell\ge2$ as in the [bounded inverse filter, (5)][filter].

## Undivided coefficients after subtracting the finite-range covariance

Let $K$ be the filtered inverse of $A$. In singular coordinates it multiplies the inverse on each nonzero pair by $f_\ell(1-r_k(\sigma_i^2)^2)$, and vanishes on the kernel. It is skew because the inverse congruence carries the filtered skew blocks in the paired basis back to the original basis. Its norm is at most $4/s$ and its range is at most $4k\ell-1$. Write $\rho_i=1-f_\ell(1-r_k(\sigma_i^2)^2)$ for the residual multiplier. Then $0\le\rho_i\le1$, $\rho_i=1$ at $\sigma_i=0$, and $\rho_i\le e^{-\ell/8}$ for $\sigma_i\ge s$.

Remove the Wick factor with covariance $K$ from the original generating polynomial by multiplying by its inverse Grassmann exponential, in the same source convention. At invertible $A$ the residual covariance is $A^{-1}-K$. The degree-$2j$ undivided reading on orthonormal rows has maximum absolute value
$$
 \max_{\substack{|I|=j\\\mathrm{singular\ pair\ subsets}}}
       \prod_{i\notin I}\sigma_i\prod_{i\in I}\rho_i .
 \tag{1}
$$
Indeed in the paired basis only selections of whole pairs survive, with the oriented vacuum times their residual inverse factors. For arbitrary orthonormal rows the squared magnitude of their residual Pfaffian is the absolute determinant of the compressed skew covariance. Its determinant is bounded by the product of the largest $2j$ singular values of $A^{-1}-K$, by the exterior-power norm. Equality is attained on the corresponding $j$ paired planes. Multiplying by the vacuum and canceling the selected $\sigma_i$ gives (1). For arbitrary rows multiply by the square root of their Hermitian Gram determinant, bounded by their norm product. All signs and phases remain in the original generating polynomial.

At a kernel keep the paired basis fixed and approach through positive singular values in its zero blocks. Undivided original coefficients are polynomials in the entries of $A$; the removed Gaussian is polynomial in $A,A^*$ at each finite degree. Both the coefficient tensor and its maximum on orthonormal rows are continuous. Thus (1) applies at the kernel, with empty products equal to one. If $j$ is smaller than the number of zero pairs every complementary product is zero. If $j$ equals that number, the selection of exactly the zero pairs survives with the original complementary orientation. This is the saturation sector which would be discarded by dividing by the vacuum.

## Counting the pairs required by the supports

Take $2p$ unit fine linear rows in the original order, each supported in one of finitely many regions at pairwise fine graph distance at least $d>4k\ell-1$. Suppose exactly $2h$ regions contain an odd number of rows. Within each region keep all coincidences and contractions. To recover the original reading restore the Gaussian with covariance $K$. Selecting $2j$ residual rows leaves a short-covariance Pfaffian on the other $2p-2j$. This latter matrix splits across regions. Each region must retain an even number of short rows for the term to survive. Hence $j\ge h$. Define $F_j(U)$ as the maximum of $\prod_{i\notin I}\sigma_i$ for $|I|=j$, including the vacuum $F_0(U)=|\operatorname{Pf}(A)|$. With $(x)_+=\max(x,0)$ the absolute undivided reading obeys
$$
 \sum_{\substack{j=h,\ldots,p\\\mathrm{residual\ pair\ counts}}}
 \binom{2p}{2j}\left(\frac4s\right)^{p-j}
 F_j(U)\exp\left[-\frac{\ell}{8}(j-r(U))_+\right]
 \quad\text{as an upper bound.}
 \tag{2}
$$
The short Pfaffian costs at most $(4/s)^{p-j}$ times the norms of its rows. For the one-pair Chebyshev residual of the earlier gate, the same argument works with short cost $2J/9$ at degree $J$ and high multiplier bounded by $2q^J$, with $q=(9-s)/(9+s)$. This follows from (1) of the [bare polynomial estimate][filter] and the paired proof above, using absolute values for that signed residual. In (1) a surviving subset of $j$ pairs uses at least $(j-r(U))_+$ singular pairs at or above $s$. This establishes (2) on all fields. Arbitrary row norms enter by their product. Bounded gauge spectators enter before integration by their actual supremum. Finite sums of marked words follow by linearity with the literal test coefficients. For centered terminal words add their site-diagonal contact to the short covariance and compose both factors with their actual mean rows $B$. With disjoint cells separated by the same fine distance, the short cost per pair is at most $1/2+4/(Ls)$ and the residual $2j$-row cost gains $L^{-j}$ in (1). This retains contacts within the odd regions at every blocking depth.

For four single gluino marks in four separated regions $h=p=2$. On a field with at most one pair below $s$, at least one factor $e^{-\ell/8}$ multiplies $F_2(U)$. At a field with two exactly zero pairs the vacuum and every two-mark reading vanish, while four marks can saturate both zero pairs. The distinction concerns the original one-gluino Pfaffian on one history.

## The part seen by the original marks

Multiply the residual inverse factor on each pair with $\sigma_i\ge s$ by a complex scalar $z$. At degree $2j$ the resulting undivided tensor is polynomial in $z$. On the disk $|z|\le e^{\ell/8}$ all paired multipliers have modulus at most one, so (1) bounds its comass by $F_j(U)$. Here comass means the supremum on orthonormal lists of $2j$ rows. Evaluation at $z=0$ keeps only lists of low pairs. Evaluation at $z=1$ restores the actual residual. Subtract the value at zero and apply Schwarz's lemma to each evaluation on a unit frame. The difference has comass at most $2 e^{-\ell/8}F_j(U)$, uniformly in $j$. When $F_j=0$ the tensor vanishes on the disk. The argument applies at exact zeros by the paired-basis continuation in (1).

For a chosen list of residual source columns $f_i$ indexed by $I$, let $\Pi_s=\mathbf1_{[0,s^2)}(AA^*)$ be their low singular projection in the original pairing $f_i^T A^{-1}f_{i'}$. At $z=0$ all those columns may be replaced by $\Pi_s f_i$. Its absolute reading is bounded by
$$
 \mathbf1_{\{r(U)\ge j\}} F_j(U)
 \sqrt{\det\!\left[\langle\Pi_s f_i,\Pi_s f_{i'}\rangle\right]_{i,i'\in I}} .
 \tag{3}
$$
Indeed the determinant gives the squared exterior volume of the projected columns and the residual uses $j$ distinct low pairs. Its value is invariant under the choice of frame in a degenerate singular space. The complete expansion keeps only lists $I$ meeting each parity-odd region in an odd number of rows. Thus the gauge integral can retain both the number of accessible low pairs and the volume spanned by the actual projected marks. Either factor can vanish.

There is a degree-independent version for centered terminal marks. On each history use the existing common cofactor bound $H_s(U)=\max_j s^j F_j(U)$ and assume $v=1/(Ls)\le1/32$. For a product of tests on separated cells with $2h$ odd factors, normalize each test by its supremum coefficient sum. At unit bounds the absolute **undivided** reading is at most
$$
 H_s(U)(32v)^h\,\exp[-\ell(h-r(U))_+/8].
 \tag{4}
$$
In fact the short bound is now $\gamma=1/2+4v\le5/8$, and $L^{-j}F_j\le v^j H_s$. At $v=1/32$ the sum of the binomial short/long weights is bounded by $(\sqrt{5/8}+1/\sqrt{32})^{2p}\le1$. For smaller $v$ every surviving term gains $(32v)^h$ and the exponential in (4). This uses the entire source word, including contacts and gauge-dependent coefficients. Replacing every residual coefficient by its low-only value costs at most $2e^{-\ell/8}H_s(U)(32v)^h$ by the disk estimate, with no dependence on terminal degree or volume. The resulting low-only reading vanishes identically when $r(U)<h$. Integrating these inequalities against the true gauge measure and dividing by $Z_m$ leaves precisely the corresponding cofactor-weighted cost. An estimate of that cost on the tuned mass family is still required.

## Two scalar gauge integrals

Order the $\sigma_i$ increasingly. In the maximum defining $H_s$ it is optimal to replace precisely the singular values smaller than $s$ by $s$. Thus the common bound used in (4) is the single positive density
$$
 H_s(U)=\prod_i\max(s,\sigma_i),\qquad
 H_{us}(U)\ge u^{r(U)}H_s(U)\quad(u>1).
$$
Write $Z_{\rm clip}(s)$ for its integral against the original unnormalized Wilson gauge measure. Fix $h\ge1$, $\alpha=e^{-\ell/8}$ and $1<u\le1/\alpha$. For $0\le r\le h$, $\alpha^{h-r}$ as a function of $u^r$ lies below the chord joining its values at $1$ and $u^h$: the power $\log(1/\alpha)/\log u$ is at least one. For $r>h$ the chord continues above one. Substituting $r=r(U)$ and integrating (4) gives the absolute physical reading at most
$$
 (32v)^h\left[
 \alpha^h\frac{Z_{\rm clip}(s)}{Z_m}
 +\frac{1-\alpha^h}{u^h-1}\,
   \frac{Z_{\rm clip}(us)-Z_{\rm clip}(s)}{Z_m}
 \right].
 \tag{5}
$$
This holds before any probabilistic replacement of the original sea. The two scalar integrals use the same bare mass, gauge coupling, cutoffs and thermal seam. The subtraction has a nonnegative integrand on every history. At positive threshold the right derivative of $Z_{\rm clip}(s)$ equals $s^{-1}\int H_s(U)\,\#\{i:\sigma_i\le s\}\,d\mu_{\rm g}(U)$, with $d\mu_{\rm g}$ the Wilson gauge measure. The left derivative counts strictly smaller pairs. This follows by one-sided differentiation of the finite product and domination on a compact interval of positive thresholds. At $m>0$ and $us\le m$ every singular value is at least $m$ by accretivity. Both scalar integrals then equal the physical $Z_m$ and (5) reduces to $(32v\alpha)^h$.

On a fixed strict subpole trajectory choose $2s=c_b/\beta$ in the [all-degree signed estimate][signed], decreasing $c_b$ if needed to lie below its good-field singular floor. On the good event $H_{2s}=H_s=p_m$. On the exceptional event the integrated $H_{2s}$ costs at most $\varepsilon Z_m$, with $\varepsilon\le C_b e^{-c\beta^2}$. Thus $Z_{\rm clip}(s)/Z_m\le1+2\varepsilon$ and the scalar difference costs at most $\varepsilon Z_m$. For even $\ell\ge6$ choose $u=2$. This gives
$$
 (32v)^h\left[(1+2\varepsilon)e^{-h\ell/8}
              +\frac{\varepsilon}{2^h-1}\right]
 \tag{6}
$$
as a bound uniform in the number of source coordinates in each region. The same scalar integrals at the critical mass would control the low-mode occupation in this upper bound. A nonzero gluino norm still needs a signed lower bound using the actual projected source directions.

## Consequence at the physical separation

For fine rows let $Z_m>0$ denote the original signed normalization and integrate with the unnormalized Wilson gauge measure. Divide the sum of the terms of (2) with their exponential omitted by $Z_m$ after integration. This quantity is an upper bound on the absolute error budget before using the low-pair count. No sign assumption on the physical Pfaffian is needed. On $r(U)<h$ its absolute contribution is at most $e^{-\ell/8}$ times that restricted budget. On $r(U)\ge h$ use the same budget restricted to that event.

For example take $d\ge c_0N$ at fixed positive $c_0$, $s=(\log N)^2/N\le1$, and $\ell=2\lfloor d/(8k)\rfloor$. For large $N$, $\ell\ge ds/40-2$ and $4k\ell-1<d$. If the full budget just specified grows at most polynomially in $N$, the absolute contribution from $r(U)<h$ tends to zero faster than every inverse power of $N$. Thus a nonzero limiting reading requires a nonvanishing restricted undivided budget on fields with at least $h$ distinct pairs below $(\log N)^2/N$. The statement also applies after polynomial source rescalings accounted for in the budget. Establishing that budget and the nonzero signed marked reading on the physical Ward-tuned trajectory remains open. A low-mode count alone supplies neither quantity. OpenAI Codex's distinct scope reviewer checked the singular limit, the parity selection, the simultaneous high-pair bound on the complex disk and the projected Gram determinant.

[Exact singular and nonsingular checks](check_separated_low_pairs.py) · [One-pair antecedent][two] · [Three-circle bound on strict subpole trajectories](separated_ward_mass_derivatives.md)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[two]: ../continuum/x3_chebyshev_source_delocalization_gate.md
[filter]: even_gauge_representatives.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L24
[chiral]: buffered_averaged_reflection.md

[signed]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
