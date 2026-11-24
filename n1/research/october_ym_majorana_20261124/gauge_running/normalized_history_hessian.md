# Finite-width gauge Hessian and the local Haar contribution to its running

Human operator Li Botao. OpenAI Codex, 24 November 2026. This concerns the quadratic response of the **actual normalized** Wilson gauge transitions in the physical history. The bare Wilson gauge term has coefficient $\beta_0=g_0^{-2}$ in front of its dimensionless action here; a normalized 81-path transition at level $\ell$ has stiffness $t_\ell=4\beta_\ell$ with $\beta_\ell=g_\ell^{-2}$. Evaluate around the identity history on periodic gauge lattices, retaining every Pauli direction. The final Gaussian minimization below is the Schur complement of the full history Hessian. The second derivative of the integrated interacting log-density also contains connected covariances.

## The true kernel correction is positive

Let $A_\ell$ be a real Pauli tangent on the gauge links at level $\ell$. For its parent edge $e$ write $p_r(A_{\ell-1})$ for the signed sum of the fine tangents along the actual ordered connector–line–reverse-connector path at offset $r\in\{0,1,2\}^4$. The symbol $B A_{\ell-1}$ is their uniform mean over all 81 offsets. Put $\operatorname{Var}_r p_r=\mathbb E_r|p_r-\mathbb E_r p_r|^2$ with the real Pauli metric. At the identity, the quadratic Taylor terms of $q=\operatorname{tr}(U_{\ell,e}^{-1}M_e)/2$ and $a=\sqrt{\det M_e}$ are

$$
 [q]_2=-\tfrac18\mathbb E_r|p_r-A_{\ell,e}|^2,\qquad
 [a]_2=-\tfrac18\operatorname{Var}_r p_r .
$$

Each path is a unit quaternion with tangent $ip_r\cdot\sigma/2$; the real part of its quadratic coefficient is $-|p_r|^2/8$. Taking the quaternion norm of the mean adds $|\mathbb E_r p_r|^2/8$, proving the second equality including noncommuting tangent directions. With the original kernel energy $V_g=4(1-q)+g^2[\log Z(ta)-\log Z(t)]$, its full quadratic term is exactly

$$
 [\beta_\ell V_{g_\ell,e}]_2=
 \tfrac12\beta_\ell |A_{\ell,e}-(BA_{\ell-1})_e|^2+
 \tfrac12\beta_\ell\kappa_\ell\,\operatorname{Var}_r p_r,\qquad
 \kappa_\ell=1-(\log Z)'(t_\ell).
 \tag{1}
$$

This coefficient uses only the specified stiffness. In the exact Haar integral put $u=1-\operatorname{tr}(U)/2$. Its law is proportional on $[0,2]$ to $e^{-tu}u^{1/2}(1-u/2)^{1/2}du$. Thus $\kappa=\mathbb E_t u$. Relative to a gamma law of shape $3/2$ and rate $t$, the last factor extended by zero is decreasing. Its covariance with $u$ is nonpositive by averaging over two independent copies. Also $(\log Z)'(t)\ge0$ at $t\ge0$ by its even positive power series. Hence

$$
 0<\kappa_\ell\le\min\{1,\,3/(2t_\ell)\}.
 \tag{2}
$$

On $|z/t-1|\le1/4$ the [analytic normalizer bound (8)–(9)](../../stage35_followup_20261124/kernel_normalization/exact_normalization.md) gives $|\log Z(z)-z+(3/2)\log z-(1/2)\log(2/\pi)|\le4/t$ for $t\ge64$. Cauchy's derivative estimate gives $|\kappa-3/(2t)|\le16/t^2$.

## A flux bound in the original scale units

Write $d$ for the oriented plaquette coboundary and $\|\cdot\|_2$ for the unnormalized square sum over the sites, orientations and Pauli colors on the indicated scale. Define the residual $r_\ell=A_\ell-B A_{\ell-1}$. For every history of linear gauge fields and every $k$,

$$
 \|dA_k\|_2\le\|dA_0\|_2+
        \sqrt{24}\sum_{\substack{1\le\ell\le k\\\mathrm{blocking\ levels}}}
                   3^{-(k-\ell)}\|r_\ell\|_2 .
 \tag{3}
$$

Indeed the sum of $B A$ around a closed square equals the common-offset average of its linearly dilated fine square: the endpoint connectors cancel. Iterating averages over the offsets $0,\ldots,n-1$ in each coordinate, $n=3^{k-\ell}$. A side-$n$ square boundary acting on a residual has nonnegative absolute incidence matrix with row $4n$ and column $6/n^3$. Its square-norm bound is $\sqrt{24}/n$. At level zero fill the side-$3^k$ squares only once; the plaquette average then has row $(3^k)^2$, column $(3^k)^{-2}$ and norm at most one. All these counts keep periodic coincidences with multiplicity. [Physical contour and incidence proof](../history_scalar/physical_history_coercivity.md)

Write $\mathcal Q_0(A)=\tfrac12[\beta_0\|dA_0\|_2^2+\sum_{\ell=1}^j\beta_\ell\|r_\ell\|_2^2]$ for the linear action with the reference mean-square kernels and $\mathcal Q(A)$ for the full quadratic action including (1). The linear version of the certified [81-path filling bound](../../stage40_20261124/compact/averaged_compact_coercivity.md) gives

$$
 \sum_{\substack{e\\\mathrm{coarse\ edges}}}\operatorname{Var}_r p_r
 \le\sum_e\mathbb E_r|p_r-p_0|^2\le14\|dA_{\ell-1}\|_2^2 .
$$

The chord squares on both sides of the original inequality have the same factor $1/4$ in Pauli coordinates. By weighted Cauchy–Schwarz in (3), each $\|dA_k\|_2^2$ is at most $2\mathcal Q_0(A)[\beta_0^{-1}+24\sum_{\ell=1}^k9^{-(k-\ell)}\beta_\ell^{-1}]$. Minimize both quadratic forms over all earlier tangent fields at fixed $A_j$, with their respective fixed terminal gauge frames. Null directions may equivalently be treated by taking infima. Thus for the two terminal quadratic functionals,

$$
\begin{aligned}
 0\le \inf\mathcal Q-\inf\mathcal Q_0
 &\le 14\left\{\sum_{\ell=1}^j\beta_\ell\kappa_\ell
      \left[\beta_0^{-1}
          +24\sum_{s=1}^{\ell-1}9^{-(\ell-1-s)}\beta_s^{-1}\right]\right\}
          \inf\mathcal Q_0 .
 \tag{4}
\end{aligned}
$$

The upper bound follows by taking a minimizer or minimizing sequence of the **reference** action in the earlier uniform pointwise inequality. For common $g$, the bracket in (4) is at most $28/\beta_0$, giving a relative coefficient at most $392\sum_\ell\kappa_\ell\le147jg^2$. This multiplicative comparison controls all momenta, gauge zero directions and physical volumes at arbitrary depth without a terminal-cell-radius factor. It permits accumulation with the number of steps.

## The affine curvature row and its coefficient

On the cover take a single Cartan color with constant fine plaquette curvature $F_{\mu\nu}$ in the usual Pauli coordinates. The linear test link is $A_\mu(x)=-(x-X)^\nu F_{\mu\nu}/2$. The path difference from the straight triple is the flux through the strips between that triple and its translated path, including both actual endpoint connectors:

$$
 p_r-p_0=3\sum_{\substack{\nu\ne\mu\\\mathrm{lattice\ directions}}}
                     r_\nu F_{\nu\mu},\qquad
 \operatorname{Var}_r p_r=6\sum_{\nu\ne\mu}|F_{\nu\mu}|^2.
$$

Each offset coordinate has variance $2/3$, and distinct coordinates have zero covariance. Summing over the four outgoing edges gives $12\sum_{\mu<\nu}|F_{\mu\nu}|^2$ per coarse site. Also $d B A=9F$ by the translated-square identity. Iterating the affine fields with $A_\ell=B A_{\ell-1}$ gives zero residuals. The fine curvature has vanishing divergence, hence the first variation of the fine Wilson quadratic energy is zero for every finitely supported variation. This is the affine stationary test history of the reference quadratic action in (3), up to gauge frames; the output additive constant can be adjusted by a fine constant link tangent.

At one transition the output Cartan curvature is $9F$. The added quadratic action in (1) evaluated on this affine history, per outgoing site, is

$$
 6\beta_\ell\kappa_\ell\sum_{\mu<\nu}|F_{\mu\nu}|^2
 =\frac{4}{27}\beta_\ell\kappa_\ell
       \sum_{\mu<\nu}\operatorname{tr}\!\left[
           (9F_{\mu\nu}\sigma_3/2)^2\right].
 \tag{5}
$$

The decrease of cell count by $81$ and squared increase of curvature by $81$ cancel in four dimensions; thus its marginal contribution from level $\ell$ is unchanged when expressed at a later lattice spacing. This is a direct evaluation on the unperturbed affine history. For the actual first-block log asymptotic, the Haar term $(3/2)\log a_e$ in the [integrated saddle](../stationary_response/one_loop_response.md) has quadratic part $-3\operatorname{Var}_r p_r/16$. The differentiated stationary equation for the classical center is precisely the strictly convex conditional quadratic variation above in forest coordinates. Thus the affine stationary lift is the derivative of the center on this cover test, with the corresponding local gauge transformation fixing the forest. The first differential of $\log a_e$ vanishes at identity, so no second center derivative enters this quadratic response. Consequently its cover log coefficient on each diagonal $\operatorname{tr} F_{\mu\nu}^2$ is exactly $-1/18$; all off-diagonal plane coefficients of this Haar term vanish. For $t_\ell\ge64$, $|(4/27)\beta_\ell\kappa_\ell-1/18|\le 4/(27\beta_\ell)$ by (2) and the derivative remainder. This equality separates the normalized-kernel contribution to the actual one-loop coefficient. The gauge Hessian determinant and lifted Majorana determinant also enter the integrated coefficient. The bound (4) and the single Haar marginal contribution do not establish the total physical beta function, renormalized trajectory, or next-step closure.
