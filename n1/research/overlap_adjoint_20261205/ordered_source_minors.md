# A fixed-degree massless comparison using the lowest ordered singular values

Issue #305, C14. Li Botao (operator), OpenAI Codex (derivation). The November massive QCD [restricted Gaussian form and complementary minor](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Minors.lean#L45-L74) integrate the unsaturated coordinates before taking any inverse. Here the complement is a single Majorana Pfaffian with the original positive-exponent orientation. This comparison for the full physical terminal words needs only ordered singular values, and is independent of the extensive hard vacuum mass factor.

Let $\sigma_1\le\cdots\le\sigma_n$ be the singular values of the original massless $D$, counting all $n=12N^4$ spin-colour-site coordinates. Then $\operatorname{Pf}(CD)=\prod_{i=1}^n\sigma_i^{1/2}$ by the original nonnegative orientation and unitary $C$. For a word of even degree $k\le n$ at block width $b=3^j\ge3$, use the following positive majorant:
$$
 \left(\prod_{\substack{1\le i\le k\\\mathrm{ordered\ singular\ values}}}
          \max(\sigma_i,1/b)^{1/2}\right)
 \left(\prod_{\substack{k<i\le n\\\mathrm{ordered\ singular\ values}}}
          \sigma_i^{1/2}\right).                                      \tag{1}
$$
It coincides with the physical vacuum whenever $\sigma_1\ge1/b$. It vanishes for $\dim\ker D>k$. Its gauge integral against the unchanged plaquette factors is strictly positive by the flat thermal anchor. The formula is continuous at eigenvalue crossings and uses no choice of possibly degenerate eigenvectors.

For any $l$ even orthonormal fine source rows, extend the rows to a unitary change of variables of the entire Grassmann field. Its Jacobian has modulus one. Saturation by those $l$ rows leaves the Pfaffian on the unsaturated coordinates. Its absolute square is the absolute determinant of a two-sided isometric compression of $CD$, after the corresponding unitary congruence. The operator norm on the $(n-l)$th exterior power is at most the product of the largest $n-l$ singular values of $D$, also when $D$ is singular. Consequently the unnormalized reading is bounded by
$$
 \prod_{\substack{l<i\le n\\\mathrm{ordered\ singular\ values}}}\sigma_i^{1/2}.
$$
For arbitrary rows this expression is multiplied by their exterior volume, the square root of their Gram determinant. The bound is sharp over freely chosen fine orthonormal rows: a skew unitary congruence splits $CD$ into two-coordinate blocks with doubly repeated singular values. Saturate the $l/2$ blocks with smallest singular values. This algebraic sharpness concerns unrestricted fine rows.

For the [actual terminal word](axial_block_contacts.md) take normalized rows of norm at most one. In its noise expansion an even subset of $k-l$ rows contracted with the Gaussian contact has coefficient of modulus at most $c_b^{(k-l)/2}$, where $c_b=(1-b^{-1})/2$. The remaining mean rows use $b^{-1/2}Q_b$ and have exterior volume at most $b^{-l/2}$ by coisometry. The preceding complementary-minor estimate times $b^{-l/2}$ is bounded by (1): use $\max(\sigma_i,1/b)\ge1/b$ on the first $l$ indices and $\max(\sigma_i,1/b)\ge\sigma_i$ on the rest. Summing the even subsets bounds the absolute full word by (1) times
$$
 \frac{(1+\sqrt{c_b})^k+(1-\sqrt{c_b})^k}{2}.                         \tag{2}
$$
This includes every collision contact. Odd words vanish. Gauge-dependent rows may be used pointwise. Integration against a bounded gauge spectator introduces its supremum norm. Thus a uniform bound for the integral of (1) divided by $Z_0$ suffices for all physical words through degree $k$ with bounded row norms. At fixed degree (2) is bounded independently of both volumes by $[(1+1/\sqrt2)^k+(1-1/\sqrt2)^k]/2$, since only even powers of $\sqrt{c_b}$ occur. For degree two, all singular configurations have at least four zero modes in the untwisted theory, so the criterion reduces to boundedness of the original vacuum expectation of $\max(1,1/(b\sigma_1))$. Higher degrees retain the detected and potentially undetected vacuum-null strata through (1); the estimate may overcount fine directions invisible to the actual terminal rows.

For positive even $k$ there is an exact probability test for this sufficient estimate. At $k=0$ the ratio of the integrals is one. Normalize the positive gauge measure having density (1) times the original gauge weight. Where (1) is positive, hence almost surely, the ratio of the original vacuum density to (1) is
$$
 \prod_{\substack{1\le i\le k\\\mathrm{ordered\ singular\ values}}}
              \min(1,b\sigma_i)^{1/2}.
$$
Its expectation is $Z_0$ divided by the integral of (1). If $b\sigma_1\ge\epsilon$ has probability at least $p>0$ for some $0<\epsilon\le1$ independent of cutoff, the expectation is at least $p\epsilon^{k/2}$. Conversely if the expectation is at least $h>0$, choose $\epsilon=h^2/4$ for $k\ge1$. On the complementary event the product is at most $\sqrt\epsilon=h/2$, so the stated event has probability at least $h/2$. This equivalence is for the integral of (1); sufficiency for the declared physical rows follows from (2). Establishing the probability bound under these actual spectral weights on the Ward family is open.
