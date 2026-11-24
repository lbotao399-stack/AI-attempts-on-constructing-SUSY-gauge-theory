# Joint all-axis force resampling for finite original local source coefficients

Under the same hypotheses and signed mass interval as [the vacuum theorem](physical_running_local_resampling.md), insert $2k$ fixed norm-one spin-color point rows at arbitrary fine sites into the original normalized Berezin integral. Let $\nu_f$ be the resulting signed or complex measure on gauges divided by the **original signed vacuum** $Z_m$, and $\nu_{f,\rm ext}$ its exterior marginal. The source's integrated value is allowed to vanish. For $J$ marked links with no common plaquette, and their three-component Wilson forces $F_e$, one has

$$
 \left\|\nu_f-\nu_{f,\rm ext}\prod_e\mu_{\beta,e}\right\|_{\rm TV}
 +\left\|(\mathrm{ext},(F_e/\sqrt\beta)_e)_*\nu_f
       -\nu_{f,\rm ext}\otimes\mathcal N(0,3I/2)^{\otimes J}\right\|_{\rm TV}
     \le C_k J\bigl(\beta^{-1/2}+B/\beta+\varepsilon\bigr).                   \tag{1}
$$
The measure $\mu_{\beta,e}$ is the pure Wilson conditional for the marked link. Uniformly bounded finite sums of such local rows follow by multilinearity. Variable source order carries the displayed dependence on $k$.

Write $P_f$ for the complete complementary minor polynomial. On the good event $H_0>d_0I$ every original covariance entry between point rows is bounded by the same numerical constant $C$ in [the local resolvent theorem](local_pfaffian_force.md). Pfaffian expansion therefore bounds $|P_f|$ by $C^k(2k-1)!! |P_m|$ there. Under its **own absolute law** proportional to $e^{-\beta E}|P_f|$, the degree-24 interpolation and scalar Neumann argument give bad probability at most $\varepsilon$, just as for each fixed two-row minor. Thus

$$
 \frac{\int e^{-\beta E}|P_f|}{Z_{\rm abs}}\le\frac{C^k(2k-1)!!}{1-\varepsilon},
 \qquad
 \frac{\int_{H_0\not>d_0I}e^{-\beta E}|P_f|}{Z_{\rm abs}}
       \le\frac{\varepsilon C^k(2k-1)!!}{1-\varepsilon}.
$$
If the absolute minor vanishes identically both bounds hold directly. Every one-link derivative $X_eP_f$ is a fixed local sum of full $(2k+2)$-row minors, with two additional point rows at the hopping endpoints and uniformly bounded coefficients from $X_eD_W$. This is polynomial Berezin differentiation and remains valid at exact zeros of $D_W$. If $2k=12V$ the fixed-row saturated coefficient is independent of $D_W$ and the derivative vanishes identically. Hence $\int e^{-\beta E}|X_eP_f|/Z_{\rm abs}\le C_k/(1-\varepsilon)$ for all marked links. The rare-event sign factor converts these estimates to $Z_m$ by at most $(1-2\varepsilon)^{-1}$.

For each exterior-dependent $a_e=6-t_e/\beta\in[0,6]$, split its absolute-minor integral into the good and bad events just estimated. On the former use the pointwise vacuum domination; on the latter use $a_e\le6$. The absolute vacuum staple estimate from the resampling theorem gives

$$
                        \int a_e\,d|\nu_f|\le C_k(B/\beta+\varepsilon).
$$
In particular the same bound controls the discarded exterior $t_e<\beta$. On the remaining exterior apply the product $L^1$ Poincaré argument to $P_f$ under the positive pure conditional, then integrate its local derivatives with the original pure exterior measure and divide by $Z_m$. This proves the first comparison, without ever dividing by $\nu_{f,\rm ext}$ or the total mass of $\nu_f$. The pure conditional Gaussian approximation and its staple-dependent variance error, integrated against $|\nu_{f,\rm ext}|\le(\mathrm{ext})_*|\nu_f|$, prove the second comparison. For complex coefficients the radial-segment proof uses the complex modulus and the same triangle inequalities.

For general fixed extended rows one can sum the bound with the product of their spatial $\ell^1$ norms. Rows depending on the exterior alone may be expanded there in point coordinates with the corresponding deterministic componentwise bounds; if rows depend on the marked links, differentiating the source also differentiates those rows. Equation (1) makes no claim of small signed force error relative to an individual possibly zero source expectation.
