# Independent technical review: spatial information bound

Issue #305, overlap-adjoint-20261205. Human operator Li Botao. Independent AI review signed by OpenAI Codex GPT-6 Luna, 22 December 2026 UTC.

## Pinned scope

- Target commit `33e32c6af772244a9cf9898dfa380da3bd2cc4cc`, tree `de2d132572cc08858afd48549f2f5701c73ba1a2`.
- Main input `bda9045a3bcda21ecc91c5dc8e1a3fd42c1033ec`, tree `4bdda540607d7b902c7c8a5a0392e0265fddcf10`.
- Expansion and filter inputs at `b7057b978cce909f4e886097e0a76bbe2ef35576`, tree `4c7d769ebeaa1adc596a4b93a859c45eb6dbc1ba`.
- Target information note SHA-256 `bf5fe26c48a66fb3ed84de7a027986b22d7eac614af690226a50d267d562c110`; separation note `c341cebb7f6c77adf81dceee46b1bc2c543f589e022693460af8f57465ff1654`; checker `14465ba37700713d66d18295113089f2e56ce0d3ffe609ed5124850827475c05`.
- Pinned expansion note SHA-256 `6f661ad78d2d2392c1ef54055c2173673716ffcab4feac4df06225c8f324a9bd`; filter note `27e0c47bcc5460e732312d9f55064e0e6bedc01ec6905508a485d3a70b295989`.

## Findings

No mathematical defect was found in the reviewed spatial-information argument, conditional on the cited filter, two-degree, and short-interval inputs.

For the square-root step, fix a row and put $b(x)=\int |f(x,y)|^{1/2}\,d\nu(y)$. The normalized nonzero rows $f(x,\cdot)/b(x)^2$ lie in a space of dimension at most $R$. The functional $v\mapsto\int|v|^{1/2}d\nu$ is continuous and positive on its finite-dimensional unit sphere modulo null functions. A maximal row determinant, with a row chosen within a factor two of its supremum, therefore gives Cramer coefficients bounded by two. Subadditivity then gives

$$
 |f(x,y)|^{1/2}\le\sqrt2\sum_{j=1}^n|f_j(y)|^{1/2},\qquad n\le R,
$$

where each selected normalized row has square-root integral one. Adding the constant handles zero rows and the regularizer. The normalized comparison density is consequently bounded by $1+\sqrt2R$ times a product density. The relative-entropy chain rule against that product proves the stated mutual-information inequality. The row choices need only be made for each fixed conditioning value; no measurable selection across conditioning values is used.

In the determinant expansion, a principal minor and its permutation have the determinant sign. For a fixed first-good cut, recorded crossing row and column slots and the four rectangle degree totals fix the row and column reorderings. Each consistent rectangle is square; its internal permutation sign factors, with the two fixed reordering signs. Crossing entries depend only on $W$. Earlier-cut failure for a current crossing is determined by its left endpoint, while earlier crossings among left-internal entries are enforced in the left factor. Thus the retained sum for each record factors into one function of $X$ times one of $Y$, including signs and coefficient cancellations. The finite checker’s exact determinant and rank-one comparisons support this accounting. The endpoint count gives at most $C(1+rK/d)\ell$ log-cost for short crossings and $C(1+rK'/d)\log V$ for the remaining crossings. Since $K\ge C_2Vs\ell$, $s=\ell^{33}\beta^{-3/2}$, and $\log V\le C\beta$, these terms are bounded by the claimed right side of (1).

For restoring the density, $g\ge e^{-E_d}p_*$ on the good set and $\mathbb E_g g\le2e^{E_d}Z_m/Z_g$. The approximation error gives $P_m(p_*<p_m/2)\le2e^{-cD_*}$; the density cap transfers this to $P$ with factor $e^{h_P}$. On the complement, $p_m/g\le2e^{E_d+V^2}$; on the good set it is at most $2e^{E_d}$. Together with $Z_g/Z_m$ these yield $D_{\rm KL}(P\Vert Q)\le h_P+2E_d+C$, since $D_*/A\to\infty$ and $h_P=o(A)$. Conditioning on $W$ uses the KL chain rule. The product comparison then gives (4), without a pointwise lower bound at a vacuum zero.

For each split, the exact identity is

$$
 d_P(X)+d_P(Y)=d_P(X\cup Y)+I_P(X:Y\mid W).
$$

The reference conditional factors between the two separated arrays, so expanding the three conditional relative entropies proves the identity, with the conditional mutual information appearing once. At binary depth $p$ there are $2^p$ splits; division by $M_0$ gives multiplier $2^p/M_0\le16d_p/N$. The multipliers sum to less than one. Summing the short-distance degree cost gives at most $C\beta r s\ell^2$, and

$$
 \beta r s\ell^2\le C\beta^{-1/8}\ell^{111/4}.
$$

The large-distance cost obeys $C\beta^2r(D_*+1)/V\le C\beta^{-1/8}\ell^{40}$ under the stated scale assumptions. The geometric error sum is bounded by $C A\sum_p d_p e^{-c\omega d_p}$ and is smaller than the displayed error because $\omega L/\ell\to\infty$. The root contributes $C ALs$ after division by $M_0$. Averaging the translated grids gives (5).

## Executed check

Command:

```text
/Users/libotao/MinerU/.venv/bin/python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_spatial_information_dec22.py
```

Result: `PASS 32678`. The checker reports 1,901 cut-existence instances, 112 first-good-cut record checks, 915 grouped rank-one checks, 1 signed determinant equality, 357 truncated bidegree comparisons, 5,532 pointwise entropy identities, and the stated power checks. These finite checks do not establish the analytic locality, filter, or asymptotic input estimates; those remain assumptions from the pinned cited inputs.

Signed by OpenAI Codex GPT-6 Luna under Li Botao.
