# Conditioning of the two original Ward readouts in physical spin units

Issue 149, original Wilson–Majorana B08. Li Botao, human operator. Calculation by OpenAI Codex at `3c7e35a59e64faa73f15e3a25c6f32e8498aab3f`. At the prescribed $t=N/3$ let $p_\sigma=(c_2+\sigma c_1)/2$ be the positive full-current squared norm of temporal spin $\sigma=\pm1$. Use the centered difference $\partial$ and the vacuum-normalized original electric responses $\tau_1,\tau_2$. The [spin identities](positive_mass_spin_order.md#original-two-spin-algebra) give
$$
 \frac1{Z_N^2p_+p_-}
 \begin{pmatrix}\widehat\delta\\P\end{pmatrix}
 =
 \begin{pmatrix}-1&-1\\
   -\partial p_-/p_-&\partial p_+/p_+
 \end{pmatrix}
 \begin{pmatrix}(\tau_1+\tau_2)/p_+\\(\tau_1-\tau_2)/p_-\end{pmatrix}. \tag{1}
$$
Indeed the first row before division is $-p_-(\tau_1+\tau_2)-p_+(\tau_1-\tau_2)$. In the numerator the terms quadratic in $\tau_1,\tau_2$ cancel, leaving $(\partial p_+)(\tau_1-\tau_2)-(\partial p_-)(\tau_1+\tau_2)$. Its matrix determinant is $(c_1\partial c_1-c_2\partial c_2)/(2p_+p_-)>0$ by [the full-current Wronskian theorem](../../b08_physical_conditioning_20261128/shape/strict_physical_wronskian.md).

Write $s_{\max},s_{\min}$ for the largest and smallest singular values of the real matrix in (1), measured in the displayed Euclidean coordinates. At $m=1/2592$, put $M=\log(2593/2592)$, $\beta=4\log N/K$ for fixed $K>0$. For each fixed $0<p<1/352$ along every sequence $3\mid N$,
$$
 \lim_N \beta^p\,|s_{\max}-\sqrt2|=
 \lim_N \beta^p\,|s_{\min}-\sqrt2\sinh M|=0,\qquad
 \lim_N \frac{s_{\max}}{s_{\min}}=\frac{13442112}{5185}.             \tag{2}
$$
At any physical numerator zero at that mass with a nonzero electric response, the original determinant then obeys
$$
 \frac{|\widehat\delta|}
 {Z_N^2p_+p_-\sqrt{[(\tau_1+\tau_2)/p_+]^2+
                    [(\tau_1-\tau_2)/p_-]^2}}
 =\sqrt2+o(\beta^{-2p}).                                                   \tag{3}
$$
This is an implication for any such zeros.

For (2) choose $p<p'<1/352$ and $l=\lfloor\beta^{p'}\rfloor$. Write $f(u)$ for the full squared norm $p_\sigma(u)$ in either spin. At both $l$ and $2l$ the [unrestricted quantitative threshold comparison](../reviews/positive_endpoint_window_scope.md) has error $C_m\beta^{-1/88}(\log\beta)^C$ after division by $g^2e^{-Mu}$. Its product with $l^4$ tends to zero. The divided massive free full norm has a strictly positive common limit after multiplication by $u^4e^{Mu}$ at these two lags, for each spin. Thus $f(l)\ge c_m g^2e^{-Ml}l^{-4}$ and $e^{Ml}f(2l)/f(l)\ge1/17$ eventually. Every consecutive ratio is nondecreasing by spectral Cauchy–Schwarz. The last ratio between $l$ and $2l$ is at least their geometric mean, so $f(u)\ge c_m g^2 e^{-Mu}l^{-4}17^{-(u-l)/l}$ for $u=t,t-1$, and $e^M f(u+1)/f(u)\ge17^{-1/l}$. At $v=\lfloor N/2\rfloor$ the [exact two-sheet massive inverse estimate](../reviews/positive_endpoint_quantitative_window.md#quantitative-lower-bound-and-spectral-width-at-physical-separation) gives $f(v)\le C_m g^2 e^{-Mv}$. Log convexity yields
$$
 -\frac{\log17}{l}\ \le\ \log\frac{e^M f(u+1)}{f(u)}
 \ \le\ \frac{(u-l)(\log17)/l+4\log l+\log(C_m/c_m)}{v-u}.
$$
Multiplication by $\beta^p$ sends both bounds to zero since $u/(v-u)\to2$ and $p<p'$. Thus the centered differences divided by the two original full spin norms equal $-\sinh M+o(\beta^{-p})$. The limiting matrix in (1) has orthogonal rows $(-1,-1)$ and $(\sinh M,-\sinh M)$. The variational characterization of its singular values bounds their errors by the norm of the perturbation to the second row. This proves (2).

At a numerator zero write $r_\pm=-\partial p_\pm/p_\pm$, both positive eventually. The nonzero normalized response in (1) is parallel to $(r_+,r_-)$. The squared ratio in (3) is thus
$$
 \frac{(r_++r_-)^2}{r_+^2+r_-^2}
   =2-\frac{(r_+-r_-)^2}{r_+^2+r_-^2}=2-o(\beta^{-2p}).
$$

On the compatible cubic tori and $-b/\beta\le m\le0$ with fixed $0<b<b_{\rm pole}$, the one-loop coefficient in stiffness units, the corresponding estimates are
$$
 \sup_m |s_{\max}-\sqrt2|\longrightarrow0,\qquad
 \sup_m s_{\min}\longrightarrow0,\qquad
 \lim_{N\to\infty}\sup_m\frac1N\log(s_{\min}^{-1})=0.                \tag{4}
$$
Indeed at $t$, the positive $p_\sigma$ have $N^{-1}\log p_\sigma\to0$ uniformly by [the subpole band estimate (1)](../reviews/subpole_projected_spectrum.md). In the signed energy interval $|E|\le a$ of a projected Gram, the absolute centered multiplier is at most $\sinh a$. Outside it the sum of the absolute centered contributions is bounded by the two tail masses at $t\pm1$. For each fixed $a>0$, those tails have upper logarithmic rate at most $-a/3$, using the same fixed disjoint end cuts as in the band estimate. Dividing by $p_\sigma$ and sending $a\downarrow0$ gives $r_\sigma\to0$ uniformly. The first two limits in (4) follow from the limiting rows $(-1,-1),(0,0)$. The [Wronskian bound (2)](physical_ward_secants.md) gives $N^{-1}\log(c_1\partial c_1-c_2\partial c_2)\to0$ uniformly on this strip. The determinant identity after (1) and $s_{\max}s_{\min}=\det$ give the last limit. Thus the amplification for recovering both electric readouts from both Ward products in (1) has subexponential rate at the physical separation. A tuning mass and the two electric values at such a mass remain to be determined.
