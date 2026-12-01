# C14: what the #161 mass majorant can and cannot supply

Input: [PR #161 at 47d2c5de6e57f84328261c47aefac4ae17a6a7fb](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/161), as stated in its pinned scope: full original signed thermal source estimate via a comparison with cost $\exp[C(Nu+N^4u^{5/2})]$, $u=|m|+128/N^4$, for fixed admissible constants. This note analyzes that stated majorant; it is not a fresh verification of every coefficient estimate in the PR, nor a proof that the bound persists on a different domain.

## Scale condition for the majorant, not for the true source norm

For fixed $0<C<\infty$ independent of $N$, the displayed majorant stays bounded on a trajectory exactly when $u=O(N^{-8/5})$, or equivalently $|m|=O(N^{-8/5})$. Necessity follows from the second nonnegative term; sufficiency makes $Nu=O(N^{-3/5})$. At $|m_N|\asymp N^{-\alpha}$ with $\alpha\ge0$, the two contributions have scale $N^{1-\min(\alpha,4)}$ and $N^{4-(5/2)\min(\alpha,4)}$. The latter is critical at $\alpha=8/5$. This is a condition on usefulness of the estimate, not an obstruction theorem for the exact normalized source.

For precisely $g_N^2=K/\log N$, $\beta_N=(4/K)\log N$; thus the useful dimensionless mass scale is $O(e^{-2K\beta_N/5})$. A candidate $|m_N|\asymp g_N^2$ instead gives $\log$-majorant of order $N^4/(\log N)^{5/2}$, which diverges. The same mismatch holds if $\beta_N\asymp\log N$ and $|m|\asymp1/\beta_N$. Neither hypothesis about the true mass follows from the existing Ward reference.

At $N=42$, the entire original negative mass cap obeys $|m|\le(1/6)42^{-8/5}$, exactly by raising to fifth powers. Also $Nu+N^4u^{5/2}<3/100$ there. Therefore the known fixed-bare $N=42$ root is inside the reported mass window, provided all other hypotheses of #161 are checked on that same regulator, probe and coupling range. This neither proves an admission theorem at successive scales nor converts the fixed-period $g$ threshold into a running one. In particular a bound at one $N$ does not control the physical continuum rescaling.

## Differentiation is not justified by a real upper envelope

For $\delta=|m|>0$ the logarithmic derivative of the scalar majorant with respect to $\delta$ is $C[N+(5/2)N^4u^{3/2}]$. Even where the majorant is bounded, this derivative can grow like $N^{8/5}$ at the edge of its window. It is not a derivative upper bound for the original source response. The envelope alone has neither an outward complex neighbourhood nor an exact signed derivative comparison. The derivative of the bound is also insensitive to cancellations between the source numerator and the vacuum.

## An invariant alternate target, at the original mass

Let $A_m(U,J)$ be the original complete unnormalized Pfaffian-minor source polynomial, retaining contact and saturation terms with the same scaled source norms, and let $h(m)=\partial_m\log Z(m)$ for the original signed thermal normalizer. Where $Z(m)>0$ the exact polynomial identity after gauge integration is
$$
 \partial_m \frac{\int w(U) A_m(U,J)\,dU}{Z(m)}
 =\frac{\int w(U)[\partial_m A_m(U,J)-h(m)A_m(U,J)]\,dU}{Z(m)}.
$$
The insertion in $\partial_m A_m$ is the original full Wilson mass mark. It can be computed as a polynomial derivative through Pfaffian zeros, with no division by a background Pfaffian. This is a concrete cancellation target: do not estimate the extensive and gauge-dependent first term and the vacuum response separately. To transport a bound for a *retained conditional coefficient* the corresponding identity must instead use that very conditional normalizer and complete source/mark law, not a global $h$ substituted locally.

A sufficient stronger supplier, when the intended norm includes an absolute gauge integral before cancellation, is an integrated mass budget
$$
 \int_{m_N}^{0}\frac{\int w(U)
       \|\partial_m A_m(U,\cdot)-h(m)A_m(U,\cdot)\|_{\mathrm{complete}}\,dU}
                 {Z(m)}\,dm=O(1),
$$
together with the original complete source bound at zero and the actual signed path domain. This transports the gauge-$L^1$ complete norm without assuming phase positivity, by the fundamental theorem in that norm. For a $1/\log N$ interval a uniform $O(\log N)$ centered derivative bound would suffice; the known extensive comparison does not give it. If only signed integrated channels are required, bounding the norm after gauge integration is enough, but not for the stronger absolute norm. Combine the independently staged original reflected high-weight carrier and explicit finite action exclusion to audit the degree-zero signed normalization on any common domain; neither controls all higher source sectors or fixed-link conditioning on its own. No centered bound or qualifying trajectory is claimed.

Run: python3 -I -B c14_pr161_window_fixture.py. This checks exact $N=42$ mass and exponent caps, not the physical PR.
