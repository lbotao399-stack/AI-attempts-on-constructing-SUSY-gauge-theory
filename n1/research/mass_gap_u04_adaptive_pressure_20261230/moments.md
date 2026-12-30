# Moment estimates and physical scope

## A factorial inequality on the whole effective count

Use $S_p(t)$, $w_t$ and $T_q$ from [the subset identity](crossing.md). For $t>0$,

$$
S_p(t)T_k(t)\le(k+1)T_{k+1}(t),\qquad
S_p(t)^q T_0(t)\le q!\,T_q(t).
$$

The first inequality follows immediately by using the indicator of degree through $k$ in the [exchange formula](WardAdaptiveFlux.lean). The first term in the sum over present indices is supported through degree $k$ and the second through degree $k+1$. Where both occur the two factors add to one. The [iteration](WardAdaptiveInsertion.lean) uses only nonnegativity.

Write $R_{p,q}(t)=T_q(t)^{1/(4p)}$. For $q=4pk$ the result after taking roots is

$$
S_p(t)^k\,|\det A|^{1/2}\le (q!)^{1/(4p)}R_{p,q}(t).
$$

See [the general moment](WardAdaptiveMoment.lean), [the integer constant](WardAdaptiveSecond.lean) and [integration on the actual mass-$m$ law](WardAdaptiveMeasured.lean). The equality of the degree-zero weight with the original positive Pfaffian on the admitted support is essential. No inverse at mass zero enters the pointwise argument. For $p=2$, $k=2$, $46^8<16!<47^8$ gives

$$
\mathbb E_m\left(\sum_i\frac{b^4}{h_i^2+b^4}\right)^2\le47\mathcal R.
$$

All modes enter this sum. No threshold event is removed, and the expectation is with respect to the true ordinary sea. Outside the support the proof uses the continuous extension to establish measurability and integrability.

The factorial constant is optimal for arbitrary matrices in this method. Fix $q$ and take $N=d^2$ equal slots with $t^{2p}/h_i^p=1/d$. Then $S_p(t)=d^2/(1+d)$ and $T_q/T_0=\sum_{k\le q}\binom{d^2}k d^{-k}$. As $d\to\infty$, $S_p(t)^q T_0/T_q\to q!$ by dividing by $d^q$. Thus 46 fails at $p=k=2$ for large enough $d$. No sharpness for the interacting law is asserted.

## Index and literal low populations

In the notation of [the degree comparison](../mass_gap_u04_chiral_defect_20261230/population.md), let $\nu$ be the signed index and $L_h$ the number of singular slots at or below $h$. All thresholds are closed. For the regulated probability with $m>0$, the already proved inequalities at $p=2$ read

$$
\begin{aligned}
\mathbb E_m \nu^2 &\le16(m/b)^2\mathcal R+4\Pr_m(|\nu|=2)
&& (m\le b/4),\\
\mathbb E_m[L_h^2\mathbf1_{\{L_h\ge4\}}]&\le16(h/b)^2\mathcal R
&& (0<h\le b/4).
\end{aligned}
$$

The [specialization to ordinary probabilities](WardAdaptiveApply.lean) uses $\mathcal R\le 2e^{4+3C}\Omega$. It retains the possible index-two term. Under the further explicit hypothesis that every supported index is a multiple of four, $a^2\mathbb E_m\nu^2/(2m^2)\le8(a/b)^2(2e^{4+3C}\Omega)$. This is the term in [source 39 U13 (9)](../post100_actual_physical_source39_20261230/U13/U13-actual-smooth-spatial-axial-connected-quadratic-shell-pressure-source-dec30.md). At $b=c a/\beta_N$ it would have the desired order $\beta_N^2$ if $\Omega$ stayed bounded. The [untwisted index argument](../overlap_adjoint_20261205/nonabelian_center_index.md) is a separate written input. The theorem here does not formalize its external hypotheses.

## Remaining analytical estimate

Write $H_j=\bigcup_k E_{jk}$. Let $a_j=\pi_{s_j}(H_j)$ and $b_j=\pi_{u_j}(H_j)$. On a non-null $H_j$, denote the two conditional distributions of the second index by $p_{jk}$ and $q_{jk}$. Then

$$
\Omega=\sum_{j:b_j>0}4^j\frac{a_j^2}{b_j}
       \left(1+\chi^2(p_j\Vert q_j)\right).
$$

This is just regrouping the [finite table](probabilities.md). The sum of squared conditional probabilities divided by their partners equals $1+\chi^2$ on every non-null branch. A bound on scale masses alone misses this factor. In particular one may seek a summable majorant for these quantities, or a direct estimate of the finite total for each cutoff. Pointwise convergence for each fixed $j$ does not control the sum. The [separation examples](separation.md) also show that a **uniform summable majorant by scale** can demand more than bounded totals.

The [massless opposite-chirality estimate](../post100_actual_physical_source58_20261230/U13/U13-actual-massless-opposite-spatial-pressure-far-inverse-without-index-variance-dec30.md) uses the exact zero-mass law. The positive law studied here admits index sectors with small but nonzero mass. Applying the zero-mass estimate directly to the positive law would need an additional transfer proof. All statements here preserve the physical source and normalization. The uniform interacting estimate, complete source hierarchy and final mass gap remain open.
