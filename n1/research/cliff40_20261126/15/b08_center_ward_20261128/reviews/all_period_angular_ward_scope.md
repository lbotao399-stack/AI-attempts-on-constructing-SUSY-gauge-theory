# Odd thermal periods and the scale of the two Ward signs

Issue 149, Wilson–Majorana B08.3. Independent AI scope review by OpenAI Codex for Li Botao. Input commit `3c7e35a59e64faa73f15e3a25c6f32e8498aab3f`, reviewed proof blob `52f13ed7e8a6294839dc416ea63cd5a2c4000797`. The coupling is $g^2=K/\log N$, $\beta=4/g^2$, $3\mid N$, $K>0$ fixed. The reviewed interval is $-b/\beta\le m\le\rho_N$ with $0<b<u=4803/10000$ and $\rho_N\downarrow0$ (convergence to zero suffices). [All-period proof](../physical_period/all_period_angular_ward.md)

**Signed normalization.** On the event of no angular mark, the covariant Wilson half-Laplacian satisfies $W\ge uI/\beta$. With $h=\beta^{-1}+\max(m,0)$ the ratio $(W+mI)/(W+hI)$ in the functional calculus has lower bound $(u-b)/(u+1)$ when $m\le0$ and $u/(u+1)$ when $m\ge0$. A twist of norm $O(1/\beta)$ below the first strict margin gives inverse cost $O_b(\beta)$ on its annulus. On a nonempty marked set the positive auxiliary measure bounds the integrated two-row comass, with its signed vacuum left undivided in the numerator, by $C_b\beta e^{-c_b\beta^2}$ times the auxiliary vacuum. The same estimate with no external rows controls the signed and absolute partition functions. Any fixed polynomial spatial-sum price is absorbed since $\log N=K\beta/4$. The conditional forest works on rectangular open boxes at either parity of $N$. [Positive auxiliary law and bordered mass restoration](../physical_period/signed_temporal_decay.md)

**Electric endpoint.** Let $T$ be the physical transfer and $P$ the neutral projector, which commutes with $T$. For the contracted squared endpoint differential $D_y^*D_y$ the Hilbert–Schmidt numerator equals
$$
 \|D_yT^{N/2}P\|_{\rm HS}^2
 =\operatorname{Tr}\big[(D_yT)T^{(N-2)/2}P T^{(N-2)/2}(D_yT)^*\big]
 =\operatorname{Tr}\big[(D_yT)T^{N-2}P(D_yT)^*\big].
$$
Only the two external integer transfer kernels are differentiated. Their scalar differentiated plaquettes are therefore evaluated in the original two-slab gauge integral for odd and even $N$. On the positive clean set the all-antiperiodic one-face exponential bound transfers using the uniformly vanishing log seam error. On its complement the maximum extra one-face multiplier $e^\beta$ is absorbed in $e^{-c_b\beta^2}$. This justifies the fourth plaquette moment used with the spatial filter. With $h$ as above, $(g+|m|)/\sqrt h$ is bounded and $(g+|m|)^2/\sqrt h$ vanishes uniformly. For the omitted ket, the low spatial filter has bounded Fourier multiplier tending to zero off zero momentum under the absolutely continuous Maxwell spatial covariance. These estimates give the two full spin matrices at every fixed disjoint triple. [Original endpoint differential](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_true_unfiltered_ward_time.md)

**Conditioning on the growing range.** Let $t'\to\infty$ lie below the common diagonal $L_N\le\sqrt N$. In the existing response coordinates $p_\pm=(c_2\pm c_1)/2$ and $r_\pm=-\partial p_\pm/p_\pm$. After slowing $L_N$ to include both derivative ratios, the free radial formula gives $t'r_\pm\to4$. The two singular values of the response matrix have product $r_++r_-$ and the larger tends to $\sqrt2$ by its displayed rows. Consequently the following three limits hold uniformly throughout the mass interval:
$$
 t's_{\min}\longrightarrow4\sqrt2,\qquad
 \frac{s_{\max}}{t's_{\min}}\longrightarrow\frac14,\qquad
 (t')^4\frac{P(t')}{\widehat\delta(t')}\longrightarrow\frac{21}{2}.
$$
Both products are strictly positive there. The last ratio uses the free limits $t'\widehat\delta/(2Z_N^2p_+p_-)\to4$ and $(t')^5P/(2Z_N^2p_+p_-)\to42$ in their original normalizations. Uniform fixed-triple convergence permits one common diagonal for every displayed quantity. [Massless residue and derivative ratios](subpole_microscopic_residue.md) · [Physical response coordinates](../physical_period/physical_ward_response_conditioning.md)

**Prescribed separation.** At $t=N/3$ the angular two-row estimate applies separately at $t,t-1,t+1$ on each history. Its doubled coefficient after removing the weight $(1+m)^{2t}$ is $-2u/3$. For $m=\pm12/(25\beta)$, the unweighted upper coefficients in order of decreasing mass are
$$
 -\frac23\left(\frac{4803}{10000}+\frac{12}{25}\right)=-\frac{3201}{5000},\qquad
 -\frac23\left(\frac{4803}{10000}-\frac{12}{25}\right)=-\frac{1}{5000}.
$$
These bound $\beta N^{-1}\log\|\mathcal W(t)\|$. In the reverse direction each fixed energy window strictly inside $(0,a)$ containing the two free momentum shells gives a positive-definite spin Gram at a fixed lag. Pairing the two opposite orientations gives rate at least $-2a/3$ for $N^{-1}\log\lambda_{\min}\mathcal W(t)$. Sending $a\downarrow0$ gives the claimed rate zero at speed $N$. The physical numerator and fitting determinant still require the two respective signed electric secants. The interval of proved positive signs has $L_N/(N/3)\to0$. [Physical Wronskian and both secants](../physical_period/physical_ward_secants.md)

I replayed `python3 -I -B` on `reviews/check_conditional_angular_forest.py`, `reviews/check_subpole_residue.py`, `reviews/check_projected_thresholds.py`, and `physical_period/check_ward_secants.py` from the enclosing research directory. The four checks passed, including the latter's five even and odd thermal periods. These finite checks cover the rational forest margin, projected spin algebra and secant identities. The cutoff limits above rely on the referenced analytic estimates.
