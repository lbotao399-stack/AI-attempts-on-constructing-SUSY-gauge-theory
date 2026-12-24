# Straight thermal winding and the terminal ratios in massless vacuum units

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), overlap-adjoint-20261205, C14 and C18 at fixed terminal resolution. Human operator Li Botao. Author OpenAI Codex GPT-6 `/root`. Input main `8ccfc44cfab8606bac323fd757496a729d72b9a9`, 23 December 2026 Pacific time. First missing estimate: a positive uniform lower bound for the physical terminal vacancy or an equivalent fixed-strength margin.

Use the unchanged [December 16 terminal problem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cb7d6c68d83ecc5e92b9ce64de56eda02922084f/n1/research/overlap_adjoint_20261205/overlap_normalization_dec16.md). In particular $N=32b$, $b=3^i\ge3$, $A=N^3$, $V=N^4$, $\beta/\log N$ in a fixed positive compact interval, the smooth original gauge product $d\mu_\beta$, spatially periodic and temporally antiperiodic gluinos, and one positive adjoint Majorana power. The transported physical rows stay at their original grid. Use $p_0$ for the massless Pfaffian, $Z_0=\int p_0\,d\mu_\beta$, and $p_c=T_b/s_b^{r/2}$ for the physical top coefficient divided by its deterministic contact factor, with $s_b=(1+b^{-1})/2$ and $r=12\cdot32^4$. Thus $P_{\rm top}=p_c\,d\mu_\beta/\int p_c\,d\mu_\beta$. For a spatial site $x$ write $\Theta_x$ for the folded conjugacy angle of the straight fundamental temporal winding and $\eta(d\theta)=(1+\cos\theta)d\theta/\pi$ on $[0,\pi]$, as in [the safe-arc calculation (1)](overlap_top_winding_safe_arc_dec23.md), merged in #792.

## 1. Uniform estimate for a dominated weight

For any measurable $0\le B\le p_c$ let $w_B=\int B\,d\mu_\beta/Z_0$ and $\delta_N=e^{-N^{5/2}}$. There is a common $\varepsilon_N\to0$ such that

$$
 \frac1A\sum_x\sup_{J\text{ Borel}}\left|\frac1{Z_0}\int B
        (\mathbf1_{\{\Theta_x\in J\}}-\eta(J))\,d\mu_\beta\right|
     \le\varepsilon_N w_B+\delta_N.                                  \tag{1}
$$

For $w_B<\delta_N$ each summand is at most $w_B$. Otherwise normalize $B$ to the probability $P_B=B\,d\mu_\beta/(Z_0 w_B)$. Take $m=e^{-N^2}$ for the comparison probability $\mathbb P_m=p_m\,d\mu_\beta/Z_m$ only. The rank bound in [short slab (1)](overlap_short_slab_entropy_dec22.md) and [terminal vacuum (1)](overlap_terminal_vacuum_dec20.md) give

$$
 p_c\le C_r e^{rN^2/2}p_m,\qquad
 \log(Z_m/Z_0)\le C[A\beta^{-3/8}(1+\log\beta)+N^2(1+2\log N)].
$$

The first inequality uses $T_b\le C_r m^{-r/2}p_m$ there and $s_b\ge1/2$. In particular $0\le\log(\int p_c\,d\mu_\beta/Z_0)=o(A)$. The likelihood bound for $P_B$ is uniform in $B$:

$$
 \log\|dP_B/d\mathbb P_m\|_\infty
   \le \log C_r+rN^2/2+\log(Z_m/Z_0)+N^{5/2}=o(A).
$$

Also $dP_B/dP_{\rm top}\le(\int p_c/Z_0)/w_B$. Consequently [winding law (3)](overlap_winding_law_dec22.md) gives the second-moment log bound relative to normalized pure gauge $\mathbb P_{\rm g}$,

$$
 \log \mathbb E_{\rm g}(dP_B/d\mathbb P_{\rm g})^2
   \le C V(1+\log\beta)^{33}\beta^{-3/2}+o(A),
$$

uniformly in $B$. Jensen gives the pure-reference relative entropy bound in short slab (1) since $A=o(V(1+\log\beta)^{33}\beta^{-3/2})$. Use the proof of safe arc (1) for $P_B$. Its representation as an event-conditioned law is used there to establish the likelihood and pure-reference estimates, which have just been verified directly. [Spatial information (5)](overlap_spatial_information_dec22.md) bounds the averaged conditional entropy, short slab (3) gives the deficit bound, and [straight products (2)](overlap_straight_grid_dec22.md) contracts the resulting conditional pure line. With $\ell=1+\log\beta$ and length $\lceil\beta\ell^2\rceil$, the right side in safe arc (1) is at most

$$
 \varepsilon_N=C_r\big[\beta^{-1/16}\ell^{20}+N^{-1/4}
      +N^{-1/2}\sqrt{1+\log N}+\beta^{3/4}e^{-c\ell^2}+\beta^{-1}\big]
           =o(\beta^{-3/50}).
$$

For the first term use $1/16-3/50=1/400$. The term $\beta^{-3/8}\ell$ in the likelihood divided by $A$ is bounded by $\beta^{-1/8}\ell^{40}$. Push forward to the folded angle, which can only decrease variation, and multiply by $w_B$. This proves (1) even when $w_B$ is small in vacuum units. The rate concerns relative angular variation. Taking its square root alone gives no bound at the same rate for a root-mean-square prediction error.

## 2. One site for all strengths and all Borel arcs

Use the exact terminal chiral identities in [terminal prediction §4](overlap_terminal_prediction_dec16.md), [#749](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/749) and [the forward Cayley calculation (1)](overlap_cayley_forward_quartet_dec23.md). At the physical strength write $\rho=t_b/(1+t_b)=2/(b+1)$, and let $0\le a<1/\rho$ multiply $\rho$ on the same rows. With $M=r/4$ and the squared singular values $g_i$ of the actual terminal quadratic counted once per quartet, including those equal to zero or one, the complete weight after removing the deterministic contact factor is

$$
 p(a)=p_c\prod_{i=1}^M[g_i+a^2(1-g_i)]=\sum_{j=0}^M a^{2j}b_j,
 \quad b_j\ge0,\quad \sum_j b_j=p_c,\quad b_0=p_0 .                   \tag{2}
$$

On $p_c=0$ all coefficients vanish. If $p_c>0$ and there are $k$ exact zero quartets, their product is exactly $a^{2k}$. In particular all such saturated terms remain in (2) and contribute only from degree $k$ onward. Field weights, relative strengths and the contact factor in (2) are for the same terminal source polynomial. A degree in (2) counts Cayley quartet marks, whereas the complete physical two-list statistic below uses the original source and image labels.

For the coefficients of mass at least $\delta_N$, sum their variations after normalizing each coefficient separately. By §1 the spatial average of this sum is at most $(M+1)\varepsilon_N$. Choose a site $x_N$ whose sum is no bigger than the average. This site may depend on cutoff and the laws, and is then fixed independently of the field, strength and angular event. The coefficients of smaller mass have an absolute error bounded by $\delta_N$ at every site. Consequently, with

$$
 Y(a)=\int p(a)\,d\mu_\beta/Z_0,\qquad
 Y_J(a)=\int\mathbf1_{\{\Theta_{x_N}\in J\}}p(a)\,d\mu_\beta/Z_0,
$$

one has uniformly in $J$ and $0\le a<1/\rho$

$$
 |Y_J(a)-\eta(J)Y(a)|\le (M+1)\varepsilon_NY(a)+d_N,
 \qquad d_N=(M+1)\max(1,\rho^{-2M})\delta_N\longrightarrow0 .         \tag{3}
$$

Here $M$ is fixed and $Y(a)\ge1$. For any $J$ with $\eta(J)$ bounded below, divide (3) at $a$ by its value at zero, using $Y(0)=1$. The ratio $Y_J(a)/Y_J(0)$ equals $Y(a)$ times $1+o(\beta^{-3/50})$, uniformly. The same relative estimate holds for $Y_J(a')/Y_J(a)$ compared to $Y(a')/Y(a)$ at any two allowed strengths. The fixed safe arc has $\eta(J)=1/3$. Thus cutting to that arc at this site preserves boundedness along every subsequence and any strict asymptotic margin of the forward ratio. The physical sources and the original grid are fixed. A particular site tied to the grid need not obey this estimate.

The same choice of site preserves the mark test. Let $d(a)=\sum_j j a^{2j}\int b_j\,d\mu_\beta/(Z_0Y(a))$ and let $d_J(a)$ use the restricted weights and denominator $Y_J(a)$. Multiply the individual coefficient errors by $j a^{2j}$ and sum. The numerator error is at most $(M+1)\varepsilon_N d(a)Y(a)+M d_N$. Since $0\le d(a)\le M$, division by $Y_J(a)$ shows $|d_J(a)-d(a)|\to0$ uniformly on the same strengths and arcs. In particular a strict margin below one under this restriction would already give the unrestricted margin for all sufficiently large cutoffs.

For any fixed finite list of additional weights satisfying $0\le B\le p_c$ include their variations for masses at least $\delta_N$ in the same choice of site. Each adds at most $\varepsilon_N$ to the average. In particular take $B=p_c\mathbf1_{\{\sigma_{\min}^2\le u\}}$ at a specified threshold $u$, or a fixed finite list of thresholds. Its probability under $P_{\rm top}(\cdot\mid\Theta_{x_N}\in J)$ equals the unrestricted probability up to a relative error tending to zero plus an absolute error bounded by $C\delta_N/Y(1)$. The same statement holds for the complementary event and follows by dividing its weighted estimate by (3) at $a=1$.

For the actual two-list statistic at the base $t_b$, use $B=p_c(R_2-1)^2/(2^r-1)^2$ with $R_2=F_U(2t_b)/F_U(t_b)$ from [the two-list identity (4)](overlap_two_list_forward_gate_dec22.md). The complete source polynomial has degree at most $r$, so $1\le R_2\le 2^r$ everywhere on the support. Include this $B$ in the finite list. Multiplication back by the fixed constant preserves the absolute error tending to zero. Thus the conditional two-list second moment differs from the unrestricted second moment by a quantity tending uniformly to zero on these arcs. The statistic includes every pair of marked lists and every image multiplicity via the exact identity.

## 3. The discarded variance and scope

At the common site, (3) after normalization gives convergence in total variation of each of the massless and top angle laws to $\eta$. For the vacancy $q=\prod_i g_i$, $Y(1)q=dP_0/dP_{\rm top}$. Write $\mathcal F$ for the information of $\Theta_{x_N}$. The conditional density identity and the definition of total variation give

$$
 \mathbb E_{\rm top}|Y(1)\mathbb E_{\rm top}(q\mid\mathcal F)-1|
 =2\|P_0(\Theta_{x_N})-P_{\rm top}(\Theta_{x_N})\|_{\rm TV}=o(\beta^{-3/50}).
$$

As $0\le q\le1$, this bounds $\operatorname{Var}_{\rm top}(\mathbb E_{\rm top}(q\mid\mathcal F))$ by $o(\beta^{-3/50})/Y(1)$. For any larger information $\mathcal G$, the exact one-power budget is

$$
 \operatorname{Var}_{\rm top}(q)=
 \mathbb E_{\rm top}\operatorname{Var}_{\rm top}(q\mid\mathcal G)
 +\mathbb E_{\rm top}|\mathbb E_{\rm top}(q\mid\mathcal G)
                    -\mathbb E_{\rm top}(q\mid\mathcal F)|^2
 +\operatorname{Var}_{\rm top}(\mathbb E_{\rm top}(q\mid\mathcal F)).
$$

The first two terms still need control. The calculation supplies no cyclic estimate at the scale $\beta^{3/50}$ and leaves the spectral displacement from the perturbative flat reference open. It applies through thermal resonance and accidental kernels, and keeps charged-sector saturation through the exact factors in (2) and the complete two-list identity. It establishes neither a uniform positive quartet probability nor an interacting trajectory, source convergence, or a gate or score change.

Run `python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_winding_vacuum_units_dec23.py` for exact finite diagnostics.
