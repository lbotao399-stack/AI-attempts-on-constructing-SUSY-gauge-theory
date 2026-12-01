# Clipped-body comparison for every ordered source at fixed October depth

This is a bounded Wilson–Majorana C14/C15 result under [Stage 45][stage] and [Issue 119][issue]. Use the original thermal Wilson input, all normalized gauge and Majorana kernels, and the fixed-depth stationary history in [PR 189][history], with the same real terminal curvature and signed mass rectangle. Write \(V_k\) for the terminal-cell count. Let \(U(w)\) denote its exact principal-coordinate histories relative to the gauge-only stationary field \(v\). The complete gauge density on \(w\) is denoted by \(d\gamma\). It includes the original tagged gauge factors, exact kernel denominators and principal Haar weights. The independent endpoint orbit Haar variables can be included in \(d\gamma\) for source comparisons.

Fix a sufficiently small radius \(\rho_0>0\) at this depth. Clip only the history used by the fermions, using \(q_x(w_x)\), the Euclidean projection of \(w_x\) onto \(|q_x|\le\rho_0\) separately in each terminal cell. Let \(B(w)=\{x:|w_x|>\rho_0\}\) and \(b=|B|\). The gauge density in the comparator still uses the original unmodified \(w\). Write \(M(w)\) and \(M_c(w)=M(q(w))\) for the complete internal Majorana matrices, and \(p,p_c\) for their original oriented Pfaffians. There is a uniform gap \(\operatorname{Re}M_c\ge\gamma_k I/2\), since the original operators have finite range and their difference to the stationary reference is bounded in local row and column norm by \(C_k\rho_0\). The clipped Pfaffian is positive by orientation and accretivity.

For any ordered original canonical source subset \(I\), let \(p_I,p_{c,I}\) denote the same ordered Berezin coefficients in the two fermion polynomials, with the exact original endpoint orbit factors. One may also include any ordered retained linear sources of the actual last pin, using their matching rows at each history, and its direct external contact. There are constants \(c,C,K>0\) at fixed depth and \(r_k=K^{-1}>0\) such that if \(V_k e^{-c/g^2}\) is sufficiently small, then
\[
\begin{split}
 \frac{\int |p|\,d\gamma}{\int p\,d\gamma}&\le 1+C V_k e^{-c/g^2},\\
 \frac{\int \sup_I r_k^{|I|}|p_I|\,d\gamma}{\int p\,d\gamma}
     &\le 1+C V_k e^{-c/g^2},\\
 \sup_I r_k^{|I|}
 \left|\frac{\int p_I\,d\gamma}{\int p\,d\gamma}
           -\frac{\int p_{c,I}\,d\gamma}{\int p_c\,d\gamma}\right|
     &\le C V_k e^{-c/g^2}.
\end{split}
\tag{1}
\]
These statements use the weighted coefficient maximum, or its dual bounded-spectator coefficient sum. An unrooted absolute sum over every exterior coefficient can grow even for a product Gaussian.

## Simultaneous excursions under the clipped-body law

Set \(z_x=w_x/g\) and \(d\nu_c=p_c\,d\gamma/Z_c\) with \(Z_c=\int p_c\,d\gamma>0\). Then for all fixed subsets \(J\) of terminal cells,
\[
 \nu_c(J\subset B)\le \left[C_0 e^{-c_0/g^2}\right]^{|J|}.
 \tag{2}
\]
The simultaneous tail is a marginal bound in the complete conditional gauge history. It does not assume an independent exterior or fix rough exterior values.

First sum the normalized bond tags at fixed site tags. Subtract each local gauge factor's common constant and common smooth linear term at \(w=0\). The linear terms sum to zero by gauge stationarity. Each residual positive factor \(f_a(w;s)\) is between \(\exp[-C\sum_{x\in S_a}|z_x|^2]\) and \(\exp[C\sum_{x\in S_a}|z_x|^2]\), where \(S_a\) is a common finite field support. This follows from the tagwise quadratic Taylor remainder estimate in [the history gauge proof][history]. Taking the normalized bond sum preserves this bound regardless of zero probabilities for individual choices. Every \(f_a\) is exactly one when the field variables in \(S_a\) vanish. The site tags \(s\), at each fixed real \(w\), are distributed by the actual product of local normalized probabilities. A site's probability function depends only on a fixed finite neighborhood of \(w\) and may vanish for some tag values.

The logarithm of the site-tag-averaged gauge density still satisfies the two-region regularity estimate required by the [common-family compact marginal theorem][marginal]. Here are details that avoid taking logarithms of vanishing site weights. Enlarge each \(S_a\) by the support of every probability of a site tag appearing in \(f_a\) and by the field supports of all other factors sharing any such tag. The enlarged supports have fixed range and incidence. For disjoint sets \(J,K\), remove every factor whose enlarged support meets both sets, in each of the three evaluations at \(z_{J\cup K}\), \(z_J\), and \(z_K\). The logarithmic error in each evaluation is at most the sum of the removed factors' pointwise log bounds, since the weights of the tag sums are probabilities. After removal a nontrivial \(J\)-factor cannot share a tag with a nontrivial \(K\)-factor by the enlargement. Any site-tag law used by a remaining nontrivial \(J\)-factor depends only on \(z_J\), and similarly for \(K\). Unused tags integrate to one. The three stripped averages therefore factor with the exact same two-region identity. Each removed log bound is charged to a pair of one cell in each region at a fixed distance, by the enlarged support and its incidence. This gives the two-region bound with \(C\,{\bf1}_{d(x,y)\le R}\). The complete marginal gauge action has the same positive uniform quadratic lower and upper bounds as the tagwise action on all zero extensions, since the averaging weights are normalized. This proves the gauge part of both required inputs.

On the clipped chart write \(j(q)=\log p(v+q)-\log p(v)\). The complete fermion matrix is smooth with uniformly bounded finite-range coordinate derivatives in this chart. Its inverse has exponential off-diagonal decay, by conjugating the gapped finite-range matrix by a small exponential of the site distance. In
\[
 \partial_x\partial_y j
 =\frac12\operatorname{Tr}\big(M_c^{-1}\partial_x\partial_y M_c
    -M_c^{-1}(\partial_yM_c)M_c^{-1}(\partial_xM_c)\big)
\]
the second derivative of \(M_c\) in the unclipped coordinates only meets nearby cells, and the single derivatives have uniformly bounded local ranks. This gives \(|\partial_x\partial_y j|\le C e^{-\sigma d(x,y)}\) and bounded first derivative per cell on the entire common chart. The differentiation here is before composing with the radial projection. Subtract the actual first derivative at the gauge-only stationary history, writing
\[
 j(q(w))=\sum_x\ell_x\cdot q_x(w_x)+j_{\ge2}(q(w)).
\]
No vanishing first derivative of the Pfaffian is assumed. Absorb the displayed singleton terms into the actual shifted Haar references. Their multipliers are bounded above and below uniformly, since \(\ell_x\) is bounded and \(q_x\) is clipped. The reference measures retain uniform Gaussian upper integrals and bounded-cube lower integrals. The second-order remainder is at most \(C\sum |q_x|^2\le Cg^2\sum|z_x|^2\) in modulus, so it preserves quadratic stability for small \(g\). Its two-region difference is bounded by \(C g^2\sum_{x\in J,y\in K} e^{-\sigma d(x,y)}|z_x||z_y|\), by integrating across the rectangles generated by the clipped vectors, which stay in the common chart. Combining this with the gauge bound gives a common decreasing summable two-region kernel. The arguments apply on every zero extension.

The compact marginal theorem, with these verified inputs, gives simultaneous Gaussian density bounds relative to the modified Haar references. In particular there are \(a,B_0>0\) such that
\[
 \mathbb E_{\nu_c}\exp(a\sum_{x\in J}|z_x|^2)\le B_0^{|J|}.
\]
Markov's inequality at \(|z_x|>\rho_0/g\) proves (2).

## Sparse perturbation and all ordered Berezin coefficients

The skew difference \(\Delta=C(M-M_c)\) has nonzero entries only in a fixed-width neighborhood of \(B\), with a uniform number and size of entries per affected cell. The finite-range literal fermion pin and the endpoint charge matrix are included in this count. In particular
\[
 \sum_{i<j}|\Delta_{ij}|\le C_k b .
 \tag{3}
\]
Let \(H=\max(1,\|(CM_c)^{-1}\|)\), a uniform constant. For any ordered list of linear forms \(l_a(\psi)\), the clipped Wick expectation has modulus at most \(H^{n/2}\prod_{a=1}^{n}\|l_a\|_2\) for even \(n\), and zero for odd \(n\). This follows by compressing the skew covariance to these rows, bounding the determinant using exterior powers and their Gram determinants, and taking its square root. Repeated rows and exact zero coefficients obey the same bound.

Write the actual integrand as the clipped quadratic times the finite Grassmann exponential
\[
 \exp\big(-\sum_{i<j}\Delta_{ij}\psi_i\psi_j\big).
\]
Using the clipped Wick bound for the original \(n\) ordered source rows and each additional pair from this exponential gives
\[
 |p_I|\le p_c\, (H^{1/2} R)^{|I|}
 \sum_{j\ge0}\frac{1}{j!}
          \left(H\sum_{i<\ell}|\Delta_{i\ell}|\right)^j
 \le p_c\, K^{|I|}e^{C_1 b},
 \tag{4}
\]
where \(R\) uniformly bounds the Euclidean norms of the exact original and retained linear rows. Each clipped coefficient satisfies the same bound without \(e^{C_1 b}\). The external retained contact exponential gives a convolution over a subset of the ordered retained variables. Its coefficient on a specified even subset is bounded by a fixed constant to the number of selected variables, by the unitary onsite charge form. Summing those choices replaces \(K\) by a fixed larger value. The comparison uses the exact corresponding source rows at the two histories, which are identical when \(b=0\). Equation (4) is a finite polynomial identity followed by an estimate. It includes all source degrees through the maximal degree, including configurations with vanishing body and nonzero saturated coefficients. No inverse of \(M\) is used.

For the vacuum alone one may also use the determinant rank bound. The rank of \(\Delta\) is at most \(C_k b\), and
\[
 |p/p_c|=|\det(I+M_c^{-1}(M-M_c))|^{1/2}
 \le (1+C_k)^{C_k b}
\]
since the perturbation has uniformly bounded operator norm. The ordered-coefficient expansion (4) suffices for both body and source comparisons.

Finally set \(q_g=C_0e^{-c_0/g^2}\). Expanding the finite product
\(\prod_x[1+(e^\tau-1){\bf1}_{x\in B}]\) and using (2) gives
\[
 \mathbb E_{\nu_c} e^{\tau b}
    \le e^{(e^\tau-1)V_k q_g},\qquad
 \mathbb E_{\nu_c}[e^{\tau b};b>0]
    \le e^{(e^\tau-1)V_k q_g}-1+V_kq_g .
\]
For small \(V_kq_g\) the latter is \(O(V_kq_g)\). Good histories give equality of the original and clipped ordered polynomials. Thus
\[
 \left|\int(p_I-p_{c,I})\,d\gamma\right|/Z_c
   \le C K^{|I|}V_k q_g,\qquad
 \int p\,d\gamma\ge (1-CV_kq_g)Z_c .
\]
Take \(r_k K\le1\) and use (4) to obtain (1). The normalized difference also includes the scalar denominator error, bounded by the same vacuum estimate. Arbitrary bounded gauge-dependent coefficient spectators can be included if their coefficient sum uses the dual weight \(K^{|I|}\). The proof compares the same spectators before and after changing the fermion matrix.

At logarithmic coupling \(g^2=K_0/\log N\), the small-error condition is \(c_0/K_0>4\) at fixed depth and \(V_k=(N/3^k)^4\). The proof supplies no numerical lower bound of this size on \(c_0\) for the physically tuned coupling. The tests retain the pinned fixed-depth conditional history, so the original unblocked normalization and the scale-uniform physical source norm remain separate.

[history]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/189
[marginal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/integration/curved_compact_marginals.md

## Marked bad collars and a comparison at every volume

The connected expansion of [PR 189][history] also gives a large-volume version with exponential pressure error and a uniform comparison of signed normalized source coefficients. With constants depending only on the fixed depth and real terminal chart, one obtains
\[
 \left|\log Z-\log Z_c\right|\le C V_k e^{-c/g^2},\qquad
 1\le\frac{Z_{\rm abs}}{Z}\le e^{C V_k e^{-c/g^2}},
 \qquad Z=\int p\,d\gamma,\quad Z_{\rm abs}=\int |p|\,d\gamma .
 \tag{5}
\]
The same exponential upper bound holds when \(Z_{\rm abs}\) is replaced by the integral of the weighted coefficient maximum in (1). Furthermore the normalized source-log difference has the uniform rooted bound
\[
 \sup_x\sum_{Y\ni x} e^{b_k|Y|}
   \|(\log\mathcal Z-\log\mathcal Z_c)_Y\|_{2,r_k,c_k g}
       \le C e^{-c/g^2}.
 \tag{6}
\]
The stationary, source-free and source-only reference factors are retained in this comparison. Below \(\mathcal Z\) and \(\mathcal Z_c\) each use their own exact source-free normalization. This distinction is essential in (6).

Use exactly the gauge whitening \(w=gT^g_n\phi\), affine fermion whitening and declared factor supports in [PR 189][history]. If necessary take the ordinary bounds of its connected theorem with stricter budgets, by increasing the fixed \(n,r\) in the same order of choices and decreasing the positive coupling and Taylor radii. The two endpoints use the **same** \(n,r\), stationary reference and Haar/Jacobian constants. The stationary M and retained pin rows agree, so the fixed outside source quadratic and oriented stationary normalization are identical. Every all-good short factor is identical as well, since the finite-range whitening of bounded good values has \(|w_x|\le C_k g r<\rho_0\). The globally weak terms include the same fixed reference errors and the unchanged ordered original-source rows with their orbit frames. The retained source rows may use the clipped histories in the clipped comparator, since they have the same finite local dependence and are included in the short history deviations.

Use the identical exact partition by bad sets \(|\phi_x|>r\) and overlapping collars \(\Gamma_B\) at both endpoints. All differences occur in their short fermion factors inside the associated bad blocks. In the common coefficient-valued measures \(\nu_B\) and \(\nu_{c,B}\) on a bad collar, their difference vanishes unless \(\max_{y\in \Gamma_B}|\phi_y|\ge c_k/g\). Indeed, a changed short factor must depend on a clipped \(w_x\), and all cells in that finite whitening row are included in the factor's declared support, hence in \(\Gamma_B\). Its absolute row norm is uniformly bounded. If the entire collar is below \(c_k/g\), no such factor can change. All other hard Haar, site tag, gauge and coarse Taylor factors in the measures are identical.

The strict common bad-block bound may use a smaller fixed part of the Gaussian penalty for the threshold \(r^2|B|\) and reserve another positive fraction for \((c_k/g)^2\) on the displayed event. More explicitly, after paying the marked coarse Taylor term with its common Young inequality, split the surviving Gaussian lower exponent on the collar into three fixed positive parts for integration, \(|\phi_y|>r\) on the exact bad centers, and the extra event \(\max|\phi_y|\ge c_k/g\). Both decorated fermion weights retain the same compact coefficient bound \(e^{C_k(n)|B|}\). The triangle inequality then gives an extra factor \(e^{-c/g^2}\) in the norm of \(\nu_B-\nu_{c,B}\) compared with the common ordinary bad-block bound computed with the reserved integration and \(r\)-parts. Increase the fixed \(r\) to make this latter bound meet the strict budget; its required size remains polynomial in \(n\). The residual reference errors still decay exponentially in \(n\) after this threshold cost. In particular the **rooted** bad-collar difference norm in the connected theorem is \(O(e^{-c/g^2})\). No maximization over an exterior configuration and no new gauge measure is involved in this estimate.

Introduce an ordinary commuting coefficient variable \(\lambda\) in the collar measure,
\[
 \nu_B(\lambda)=\nu_{c,B}+\lambda(\nu_B-\nu_{c,B}).
\]
This is an algebraic interpolation of the collar measures. It need not be a probability. Use its absolute Taylor coefficient norm at radius \(R_\lambda=e^{c/(2g^2)}\), multiplying by the existing absolute Grassmann and coarse Taylor norms. The rooted difference factor with this radius is \(O(e^{-c/(2g^2)})\), so the strict budgets leave the connected overlap and tree estimates valid in the enlarged norm. The common disjoint-component product reference continues to factor because \(\lambda\) is a scalar coefficient variable. Each of its occurrences is carried by its declared collar rather than by any new support cell. The exact connected series thus has bounded rooted norm with this \(\lambda\)-radius, including its scalar body atom, uniformly in the torus volume. Its endpoint at \(\lambda=0\) is the clipped full integral and its endpoint at \(\lambda=1\) is the original full integral by their exact respective collar decompositions.

For any rooted logarithm atom, setting \(\lambda=1\) and subtracting the value at zero costs at most \(R_\lambda^{-1}\) times its enlarged norm, by the absolute Taylor coefficient sum. The common extracted reference factors cancel in the scalar logarithm difference. Taking the real part of the scalar analytic logarithms gives the original positive-endpoint real logarithms. Summing its root bound over the \(V_k\) cells proves the first estimate in (5). At the real endpoints both \(Z\) and \(Z_c\) are positive, by [PR 189][history] and clipping respectively. The absolute-body and coefficient-maximum bounds follow from \(\mathbb E_{\nu_c}e^{C_1 b}\le e^{C V_k q_g}\) and (4), without needing \(V_k q_g\) small. For the normalized source logarithm subtract each endpoint's source-free body at the same coarse Taylor parameters. This is a bounded coefficient operation, and the common fixed outside source quadratic cancels in the difference. It proves (6), with constants and radii renamed.

A further consequence concerns individual signed normalized canonical coefficients without any volume restriction. Set all exterior variables outside a specified ordered set \(I\) of size \(n\) to zero. Every surviving term of the normalized logarithms has positive Grassmann degree and its declared support contains a source cell of \(I\). Therefore their unrooted absolute norms at the established radii are at most \(C n\), and their difference is at most \(C n e^{-c/g^2}\), by summing the rooted estimates over those at most \(n\) anchors. Exponentiating in the finite exterior algebra bounds the difference of the two restricted exponentials by \(C n\exp(C n)e^{-c/g^2}\). Shrink both fixed Grassmann radii by a factor at most \(e^{-C-1}\) to absorb the factor \(n\exp(C n)\). Coefficient extraction then gives
\[
 \sup_I r_*^{|I|}
 \left|\,[\zeta^0\eta,\chi]_I\mathcal Z-
                [\zeta^0\eta,\chi]_I\mathcal Z_c\,\right|
       \le C e^{-c/g^2}
 \tag{7}
\]
for a fixed \(r_*>0\), where the notation denotes the ordered coefficient in the original and retained Grassmann variables at zero coarse Taylor mark. The same argument keeps the absolute coarse Taylor coefficient norm at the established radius. It uses the connected source logarithms and applies to their canonical ordered coefficients. The arbitrary bounded, possibly nonlocal gauge-history spectators covered by (1) for small \(V_kq_g\) have no asserted uniform extension in (7).

Equations (5)–(7) remain fixed-depth and pinned at an admitted terminal gauge background. In particular (5) is a bound on the pressure difference at all volumes, and it gives an average-sign ratio close to one only in the earlier small-\(V_kq_g\) regime. The unrestricted unblocked gauge normalization and physical-resolution source bounds along the tuned trajectory remain open.

## Exact finite replay and review

Run `python3 -I -B verify_clipped_ordered_sources.py` from this directory. It checks 1,024 ordered coefficients under sparse perturbations of an eight-coordinate skew form, including a negative body and a singular body with nonzero saturated source. It also checks exact two-region factorization after removing shared zero-capable tag factors, and the binomial excursion expansion for a correlated two-cell law.

Human operator liukn-thp. OpenAI Codex derived the clipped-body and marked-collar estimates. A separate OpenAI Codex agent reviewed the tag marginal, exact sparse Pfaffian expansion, both normalized endpoint integrals and the scope of the all-volume estimate. The canonical score is 40/100.

[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119
