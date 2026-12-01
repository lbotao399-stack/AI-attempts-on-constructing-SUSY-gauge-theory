# Spatial spectral densities of the two original centered Ward readings

Li Botao, human operator. OpenAI Codex with separately attributed OpenAI Codex AI review and joint-weight calculation by `transfer_review`. Keep the original period $N=3t$, $t\ge12$, signed vacuum $Z_N$, and the mass and coupling in the [magnetic row calculation](magnetic_row_resolvent.md). In the normalization of the [folded full-spinor formulas, (2)–(3)][full], $G_+=-\partial_0^c c_2(t)>0$ is the ordinary centered full-current derivative with reversed sign. The spatial measure $\mu_N$ assigns to each interval the unmarked one-slice expectation of (1) of the magnetic row calculation. It contains the factor $\beta/N^3$. For every bounded real Borel function $f$ on $[0,6]$ insert $f(B_m-(1+m)I)$ in the three magnetic coefficient vectors. Denote the centered mixed ordinary and gamma-zero readings of this magnetic end against the original full probe by $b_1(f)$ and $b_2(f)$, in the order of the electric column $\tau_1,\tau_2$. Filtering leaves the probe and both native clocks $t-1,t+1$ in place. Linearity recovers the complete magnetic column at $f=1$.

The two signed functionals $\sqrt{\beta t/G_+}\,b_i(f)$ are integration against real densities $\rho_i$ in $L^2(\mu_N)$. Jointly they satisfy
$$
 \left(3+\frac23(1-t^{-2})\right)\int |\rho_1|^2\,d\mu_N
       +\int |\rho_2|^2\,d\mu_N\ \le\ 2 .                            \tag{1}
$$
For the ordinary row alone $\int |\rho_1|^2\,d\mu_N\le31/120$. Both conclusions use the original cutoff-dependent $G_+$, however small it is.

For the proof, fold unequal positive eigenvalues $\lambda_r>\lambda_s$ of the Gauss-projected transfer as in [the original magnetic pair weights][paired]. Write $E=\log(\lambda_r/\lambda_s)>0$, $u=tE/2$. The physical spinor matrix elements of the magnetic insertion are those of the native two-step mark $T\widehat{\chi^B_f}T$, including the spatial sum inside the hat. At the two ends its outer factors multiply a matrix element of the single-source hat by $\lambda_r\lambda_s$. Consequently the ratio of its ordinary derivative square weight to its paired equal-slice square weight is exactly
$$
 h=\frac{\sinh E\sinh u}{\cosh(3u)}.
$$
The equal-slice weight is $(\lambda_r^N+\lambda_s^N)/(N^3 Z_N)$ times the squared amplitude of the hat. Both thermal orientations and all common momenta are present. For a test of the ordinary mixed reading at one end, Cauchy–Schwarz against the exact positive derivative weight of the full probe pays $\sqrt{G_+}$. The ordinary derivative weight on the magnetic side is $h$ times its paired weight. For the gamma-zero mixed reading the ratio of its folded weight to the ordinary weight is $\coth u$ up to the prescribed sign; assign the full $\coth u$ and the Hermitian unitary $\gamma_0$ to the magnetic side before Cauchy–Schwarz. Degenerate transitions have zero centered derivative before folding and nonnegative equal-slice mass. No value of $\coth 0$ is used.

Put $c_t=3+2(1-t^{-2})/3$. For two independent real filters $f,g$, let $Y_f,Y_g$ be their four-spinor magnetic hat amplitudes for this pair. The squared norm of $\pm\sqrt{c_t}Y_f+\coth(u)\gamma_0Y_g$ is at most $(c_t+\coth^2 u)(\|Y_f\|^2+\|Y_g\|^2)$. The precise uniform scalar bound follows from
$$
 t h(c_t+\coth^2u)=
 \frac{2t\sinh E}{\sinh(tE)}
 \left(1+\frac{(c_t-3)\sinh^2u}{1+4\sinh^2u}\right)\le2 .            \tag{2}
$$
Indeed $\sinh(tE)/(t\sinh E)$ is the mean of $\exp[(t-1-2j)E]$ over $j=0,\ldots,t-1$. Pairing signs and using $\cosh v\ge1+v^2/2$ bounds it below by $1+(t^2-1)E^2/6=1+(c_t-3)u^2$. The fraction $\sinh^2u/(1+4\sinh^2u)$ is at most $\tanh^2u\le u^2$. The order-$E^2$ coefficients show that increasing $c_t$ in (2) violates that scalar bound near zero. This sharpness concerns the scalar weights.

After weighted Cauchy–Schwarz, (2) and the two exact CAR squares yield
$$
 \frac{\beta t}{G_+}
   |\sqrt{c_t}\,b_1(f)+b_2(g)|^2
 \le2\int (f^2+g^2)\,d\mu_N.                                         \tag{3}
$$
The bounded functions are dense in the real $L^2$ space. Riesz representation on the direct sum proves (1) and countable additivity of both readings. The separate ordinary estimate follows by using the [original envelope][paired] $t h\le31/120$. In particular (1) applies to the two densities across *all* disjoint spatial bands at once.

Along each $m_N\to m_*$, $\mu_N$ converges weakly to the explicit measure (2) of the [spatial spectral calculation](magnetic_row_resolvent.md). The normalized signed readings have bounded total variation by (3). Any weak subsequential limits satisfy (3) on continuous test functions with $c_t$ replaced by $11/3$ and with the limiting positive measure. The same density argument therefore excludes a singular component of either limiting signed reading. In the iterated refinement and edge limit, each signed reading in these normalized units is bounded in absolute value by $C a$ on $[0,a]$ and $C a^{7/4}$ on $[6-a,6]$. Both vanish for every moving $a_N\to0$ by the uniform absolute convergence of the cumulative positive measure.

Finally, $T_\chi=T_{\chi^E}+T_{\chi^B}$ in the physical mark. In the original total row its two centered entries are $-G_+$ and $\partial_0^c c_1$. Thus the complete numerator, with the two independent integrations restored, has the exact spatial resolution
$$
 \frac{P}{Z_N^2}
 =G_+\tau_2+(\partial_0^c c_1)\tau_1
 =-\sqrt{\frac{G_+}{\beta t}}\int
        [G_+\rho_2+(\partial_0^c c_1)\rho_1]\,d\mu_N .                \tag{4}
$$
For a spatial band $I$, keep the same complete unfiltered coefficients multiplying the two tested mixed rows on the right. The absolute value of its contribution is at most
$$
 \sqrt{\frac{2G_+\mu_N(I)}{\beta t}
          \left(G_+^2+\frac{(\partial_0^c c_1)^2}{c_t}\right)} .
$$
Every factor outside the integral belongs to its own integrated column. The measure counts the covariant spatial spectrum of the magnetic mark. Equation (4) still needs a signed integral estimate at $m=-1/2592$ for every required cutoff.

[full]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_current_bridge_20261201/signed/full_spinor_endpoint_margin.md
[paired]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ec52621d5f3b68c565bc20562091d8332c18b6bb/n1/research/cliff40_20261126/15/b08_magnetic_thermal_envelope_20261201/complete_paired_magnetic_bound.md
