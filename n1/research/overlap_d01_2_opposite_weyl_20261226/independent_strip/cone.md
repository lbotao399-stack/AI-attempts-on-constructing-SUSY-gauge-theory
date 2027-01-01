# A fixed physical Fourier interval and a narrower summed high tail

[Issue 908](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/908), independent fourth calculation under Renko6626. See [scope and pins](README.md). All repository inputs in these notes are at **c26ffd1ab7b04d2df1a0c359c62a289902d50b93**.

## 1. The actual inputs

Take the four-sign [AP regulator §1](../../overlap_adjoint_20261205/overlap_spin_regulator_dec25.md) and [AP hierarchy §1, items 1–3 and §4](../../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md). Keep the [original calibration](../../overlap_adjoint_20261205/overlap_fitted_calibration_dec25.md) on the selected periods $d=3^i$ with $a=1/(n_0L^N)$, $n=d/a$. Use the true plaquette $W_\beta$ with collar on periodic compact links, trivial center background and all components, $m_{\rm bare}=0$, and one adjoint Majorana with exponent $+\lambda^T C D\lambda/2$, $C=-J_{\rm spin}\Gamma$, $D=(1+\Gamma\,{\rm sign}\,H)/2$. The real antiperiodic signs on every axis enter every crossing. Put $p_0=\operatorname{Pf}(CD)$ in the original orientation, $d\mu$ equal to the gauge measure times all conditional choices, and $d\mathbb P_0=p_0\,d\mu/\mathcal Z$, $\mathcal Z=\int p_0\,d\mu$. Estimates are at each fixed $d$ and fixed output level $j$ first.

At this level take disjoint sets of roots $X,Y$, with microscopic endpoint supports of their smoothed rows separated by at least a fixed physical $\Delta>0$. Use **all** output colors and spin components of the plus rows $F$ over $X$ and minus rows $G$ over $Y$. They are submatrices of
$$
 B_j=(e^{z_j/2}S_j)\cdots(e^{z_{N-1}/2} S_{N-1}),\qquad
 Z_w=\exp\Big(\sum_{j\le l<N}z_l\Big).
$$
Use the four centered boxes, original paths, raw-tree clipping, repairs and predictors on one draw. See [probe §1](../../overlap_adjoint_20261205/overlap_spectrum_probe_dec25.md) for the rows in cell units. Each field in physical units carries the extra fixed $a_j^{-3/2}$. All real transports are retained before any contraction. In the following formulas $Z=C^{-1}G^T$ and $\|\cdot\|$ is Hilbert–Schmidt except where labeled. Use, on $p_0>0$,
$$
 K=D^{-1}-1,\quad E_c=1_{\{c\}}(|D|),\quad
 k_c=\sqrt{1-c^2}/c,\quad x_c=c/a,\quad
 A_c=F E_c K Z,\qquad T=\sum_c A_c.                              \tag{1}
$$
Sum over **distinct** heights. $K$ reverses chirality and is $k_c$ times a unitary between the two chiral spaces at $0<c<1$. At one the centered block is zero. The two-row coefficient on the rest of the measure is the undivided zero since nullity is at least four. Higher coefficients keep the actual entire kernel top with all signed minors and the complementary ket by [saturation (1)](../../overlap_adjoint_20261205/overlap_mixed_saturation_dec25.md). In particular the positive complete-line coefficient below retains $(2,2)$, and equal-sign four-row tests retain $(4,0)$ and $(0,4)$. These conventions also apply to [prediction](prediction.md) and [the axial test](axial.md).

We use the original charged multiplier and wave with the placement and threshold hypotheses of [running witness §§1–3](../../overlap_adjoint_20261205/overlap_running_witness_dec25.md). For some fixed finite exponent $b$,
$$
 q=q_N=a^4\|C_{N,0}^{(3),{\rm charged}}\|_{\rm op}/h^2\asymp a/(1+N),
 \qquad Z_w+Z_w^{-1}\le C(2+N)^b,\qquad
 \|F\|^2+\|G\|^2\le C_{j,d}a Z_w .                                \tag{2}
$$
Here the inverse product in $q$ starts from the common physical reference at zero. Running witness (2)–(3) bounds both singular values of the normalized **direct** product by constant multiples of $\beta_N/\beta_0\asymp 1+N$. For the wave use its §2 AP transfer of [loop (3)–(4)](../../overlap_adjoint_20261205/overlap_window_loop_dec25.md) and [match (4)–(6)](../../overlap_adjoint_20261205/overlap_window_match_dec25.md) on the unmarked fit. Namely $|\zeta_l|\le C_L/x_l^{\rm run}$ with $x_l^{\rm run}=x+l\ell$ and $h^2|z_l-\zeta_l|\le C_A L^{-1}\|R_{l+1}\|+p_l (x_{l+1}^{\rm run})^{-3/2}$ with $\|R_{l+1}\|\le (x_{l+1}^{\rm run})^{-11/8}$ and $p_l=(x_{l+1}^{\rm run})^{o(1)}$ after delay. Thus $\sum |z_l|\le C+C\log(2+N)$. This uses a stronger input than the absolute trajectory bound alone. No sign or leading coefficient of that sum is assumed. The original signed placement hypothesis and the analogous remainder calculation are also discussed in [order vacuum §3](../../overlap_adjoint_20261205/overlap_order_vacuum_dec26.md) and [order running (3)–(4)](../../overlap_adjoint_20261205/overlap_order_running_dec26.md). No higher-order smearing is substituted. The last bound in (2) follows from $\|S_l\|_{\rm op}\le L^{-1/2}$ in [variation §3](../../overlap_adjoint_20261205/overlap_division_variation_dec24.md) with the finite number of outputs.

Define the positive energy on the vacuum by
$$
 e=q\sum_{0<c<1} k_c^2(\|F E_c\|^2+\|E_c Z\|^2).
$$
For every nonnegative multiplier $Y_0$ of the output gauge links and tags at $j$ and their fixed reference probability $\lambda_j$,
$$
 \mathbb E_0\,Y_0(1+e+\|T\|^2)\le C_{j,d}\int Y_0\,d\lambda_j.       \tag{3}
$$
For the unfiltered square take two complete output lines with their signs. Their centered coefficient on invertible draws is $p_0$ times the sum of the two squared moduli for a first row, by [spectrum rows (1)](../../overlap_adjoint_20261205/overlap_spectrum_rows_dec25.md). The quaternionic second row has the same norm. On singular draws the sign-corrected coefficient is nonnegative by [square §1](../../overlap_adjoint_20261205/overlap_division_square_dec24.md). Integrate the finite list and the empty coefficient by [density §1](../../overlap_adjoint_20261205/overlap_mixed_density_dec25.md) on the AP input. For the energy take one output and one fine complete line of opposite sign with profile one as in [positive §§1–2](../../overlap_adjoint_20261205/overlap_window_positive_dec25.md). The fine direction is bounded on this AP input by (2) and its bounded condition number. It has no scalar by charge and uses a single mark. The same density estimate applies. Use $E_c^T C=C E_c$ to get the right norm. This proves (3) on the specified ensemble. It does not require positivity of a split cross. Summing over $c$ by Cauchy–Schwarz also gives
$$
 \mathbb E_0\,Y_0 \Big(\sum_c\|A_c\|\Big)^2
       \le C_{j,d}\,W_N\int Y_0\,d\lambda_j,\qquad W_N=aZ_w/q.       \tag{4}
$$
Indeed $\sum\|A_c\|\le\|F K\|\|Z\|$. The explicit cost $W_N\asymp(1+N)Z_w$ can grow.

## 2. Exact spectral weights on an interval of Fourier times

There are $\tau_*>0$ and $\gamma>0$ depending on the separation and support constants, uniform in the gauge field, such that
$$
 \boxed{\displaystyle
 \sup_{|t|\le 2\tau_*}
  \left\|\sum_c\big(\cos(t x_c)-1\big)A_c\right\|
      \le C_{j,d}e^{-\gamma/a}.}                                    \tag{5}
$$
Here $t$ is Fourier dual to the **physical** height. We use $\rho$ below for the periodic lattice distance, with the same metric as the support separation in physical units. To prove it put $M=\Gamma D=M^\dagger$, so $M^2=|D|^2$. By the Wilson gap and finite-range approximation of regulator §1 its kernel has a bounded weighted Schur norm with weight $\exp(\alpha\rho)$ for some $\alpha>0$ in lattice maximum distance $\rho$. Indeed the range $1+2l$ approximant and error $512(1023/1024)^l$ give exponential entry decay. The number of sites per shell grows at most polynomially. The norm, maximum of both weighted sums of block norms, is submultiplicative. Enlarge its upper bound $J\ge1$ also to cover a scalar nearest-neighbor shift with this weight, for use in the axial test.

The odd entire function $(\cos(t M/a)-1)/M$ is $-\int_0^{t/a}\sin(v M)\,dv$ even at a kernel, by power series. Its weighted norm is at most $(|t|/a)\exp(J|t|/a)$. Multiply on the right by $\Gamma$ and take the opposite-Weyl compression. The removed identity of $K$ drops out because $\cos(tM/a)$ preserves chirality. The ordinary Schur norm between the two supports gains $\exp(-\alpha\Delta/a)$. Take $2J\tau_*<\alpha\Delta/4$, use (2), and decrease $\gamma$ if necessary. This proves (5). No global inverse or derivative of an eigenprojection has been bounded.

In particular every fixed even physical profile given by a finite cosine measure in this interval has a signed limit equal to its value at zero times the unfiltered coefficient. This follows in variation on retained histories from (5) and [density §§2–3](../../overlap_adjoint_20261205/overlap_mixed_density_dec25.md). It is a constraint on conditional signed heights. It does not identify the bottom atom, as [the axial test](axial.md) demonstrates.

## 3. An exact plateau at logarithmic physical radius

For **any** fixed $P>0$ one can choose $R=C_{P,j,d,\Delta}\log(2+N)$ and a smooth even $0\le b_N\le1$, identically one on $[-R/2,R/2]$ and zero outside $(-R,R)$, with
$$
 \boxed{\displaystyle
 \mathbb E_0\,Y_0\sup_{|t|\le\tau_*}
 \left\|\sum b_N(x_c)\cos(t x_c) A_c-T\right\|^2
      \le C (2+N)^{-2P}\int Y_0\,d\lambda_j.}                       \tag{6}
$$
This shrinks the necessary summed physical band for this pair from the original $2\beta_{\rm bare}(1+\log\beta_{\rm bare})^2$ to order $\log\log(1/a)$. There is a corresponding first absolute moment estimate on the summed high part, with any bounded spectator. It concerns a **smooth sum**, with no heightwise absolute values on the high part.

Here is a construction with quantitative constants. Set $m=\lfloor \tau_*R/64\rfloor$, after delay at least two, and normalize
$$
 h_R(u)=d_m\left(\frac{\sin(\tau_*u/(2m))}{\tau_*u/(2m)}\right)^{2m}
$$
to integral one. The normalizing factor is bounded above by a constant since on $|u|\le1$ the unnormalized integrand is bounded below after delay. At $|u|\ge R/8$ use $(2m/(\tau_*|u|))^{2m}$, with base at most $1/4$. The integrated tail is $O(e^{-cR})$ for $c>0$ depending only on $\tau_*$. Convolve the indicator of $[-3R/4,3R/4]$ with $h_R$. The result $g_R$ is between zero and one, within $O(e^{-cR})$ of one on $|u|\le5R/8$ and of zero on $|u|\ge7R/8$. It is the Fourier transform of an even real measure on $[-\tau_*,\tau_*]$ of total variation $O(R)$, since the power is the characteristic function of a sum of $2m$ independent uniforms and the translated integral has length $3R/2$. Patch $g_R$ smoothly to one between $R/2$ and $5R/8$, and to zero between $7R/8$ and $R$, using convex cutoffs also at the negative end. This is $b_N$ with uniform error $O(e^{-cR})$.

The cosine product formula and (5) bound the error for $g_R$ relative to $g_R(0)T$ by $O(R e^{-\gamma/a})$. The replacement and central normalization errors together cost at most $C e^{-cR}\sum\|A_c\|$. Choose $C_{P,j,d,\Delta}$ so $e^{-cR}(1+\sqrt{W_N})\le C (2+N)^{-P}$ by (2). This proves (6), including the order of the supremum. The constant can be increased to meet the same target with any fixed polynomial penalty.

The original high filter in [separation (3)](../../overlap_adjoint_20261205/overlap_spectrum_separation_dec25.md) at these signs by [spin limits §3](../../overlap_adjoint_20261205/overlap_spin_limits_dec25.md) also reproduces $T$ with superpolynomial accuracy in $a$ on these separated rows. Subtract the two summed identities at $t=0$ to match them, with the weaker rate (6). For fixed $\delta$ each cutoff at $x_c\le 2\delta$ lies in our exact plateau after delay. This procedure leaves the original scheme, all other source words and their contacts unchanged. No estimate of the error against another unbounded divided contraction follows.
