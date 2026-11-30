# Gauge-link Fisher information and the derivative of a physical Ward row

Issue 149, Wilson–Majorana B08. Integrate the terminal fermion and retain the original fine Ward insertions at $t=N/3$. Work in the [observed physical forest theorem](observed_terminal_forest_review.md) at a viable depth $L\ge A\beta^{1/4}$. Choose any subset of positive terminal links and prescribe all the other terminal links. The fine temporal and clover-sheet pins, when present, remain fixed. The estimates below hold at every prescribed exterior and are independent of the number of selected links.

Let $V$ collect the selected link values and $dV$ denote their product Haar probability. Use the history through the preceding gauge field together with the final shared site-frame tags and bond predictor tags. Separate the fixed exterior likelihood from the selected factors. The resulting positive finite measure on these histories is denoted by $d\mu$. It includes the fine Wilson weight, earlier normalized kernels, the genuine shared-tag mass and the likelihoods of all specified exterior links. Conditional on a history, each prediction $P_e$ on a selected edge $e$ is fixed. The [published last noise][step] is the product density $K(V)$ with single-bond factor proportional to $e^{zq_e}$, where $z$ is the effective last stiffness and $q_e=\operatorname{tr}_{\mathbf2}(V_eP_e^{-1})/2$ is real. The factors integrate independently to one in $dV$ at each history. The use of the same vertex tag on incident links is preserved by placing the entire tag choice in $d\mu$.

Write $P$ for the original oriented fine vacuum Pfaffian and $F$ for the original undivided fine two-gluino Ward row, including its clover and spin contractions. Both are independent of $V$ on this history space. At each $V$ the signed vacuum density and its absolute counterpart are $\rho=\int PK\,d\mu$ and $\rho_{\rm abs}=\int|P|K\,d\mu$. Similarly $S=\int FK\,d\mu$ and $S_{\rm abs}=\int|F|K\,d\mu$. The forest and separated-source estimates give
$$
 0<\rho(V),\qquad \rho_{\rm abs}(V)\le(1+\varepsilon)\rho(V),
 \qquad S_{\rm abs}(V)\le R_N\rho(V),\qquad \varepsilon\le C e^{-c\beta^2}.
 \tag{1}
$$
Here $R_N$ is any uniform absolute one-row bound on this output range. These inequalities use the whole original coefficient, also at zeros of $P$. Set $J=\int\rho\,dV>0$. The actual conditional terminal law on the selected bonds has density $\rho/J$.

**One-link noise.** For a fixed traceless anti-Hermitian matrix $X_e$ move $V_e$ to $e^{tX_e}V_e$. Write $X$ for simultaneous differentiation at $t=0$ over the selected edges. Each $X_e^2=-\|X_e\|_{\rm op}^2 I$ in the fundamental doublet, hence $X^2q_e=-\|X_e\|_{\rm op}^2q_e$. Denote by $\langle q\rangle_z$ the expectation of $q=\operatorname{tr}_{\mathbf2}(g)/2$ under the single-bond Haar law with density proportional to $e^{zq}$. This expectation is independent of the prediction by right invariance of Haar probability. It is in $[0,1]$ for $z\ge0$ by the symmetry $g\mapsto-g$. Haar invariance gives zero integrals for the first and second flow derivatives of $e^{zq_e}$, so the score $zXq_e$ has mean zero and second moment $z\langle q\rangle_z\|X_e\|_{\rm op}^2$. At fixed history the complete score $Y=X\log K=z\sum_{e\ {\rm selected}}Xq_e$ therefore satisfies exactly
$$
 \int Y K\,dV=0,
 \qquad \int Y^2 K\,dV
 =z\langle q\rangle_z\sum_{e\ {\rm selected}}\|X_e\|_{\rm op}^2.
 \tag{2}
$$
All mixed terms vanish by the conditional product of the selected noises. For $z=0$ both sides vanish.

**Marginal information.** The Fisher information for the Haar-translation flow of the selected-link law is the expectation of $(X\log\rho)^2$ in $\rho\,dV/J$. Its score can have either sign. At fixed $V$, Cauchy–Schwarz with the absolute history measure gives
$$
 \frac{|X\rho|^2}{\rho}
 \le \frac{\rho_{\rm abs}}{\rho}\int |P|Y^2K\,d\mu
 \le (1+\varepsilon)\int |P|Y^2K\,d\mu.
$$
Integrate the right side in the selected links first, keeping the complete preceding history and all last tags fixed. By (2) this is bounded by $(1+\varepsilon)z\langle q\rangle_z\sum_e\|X_e\|_{\rm op}^2\int\rho_{\rm abs}\,dV$. Integrating (1) once more bounds the last integral by $(1+\varepsilon)J$. Thus
$$
 \int |X\log\rho|^2\,\frac{\rho\,dV}{J}
 \le (1+\varepsilon)^2 z\langle q\rangle_z\sum_{e\ {\rm selected}}\|X_e\|_{\rm op}^2 .
 \tag{3}
$$
The scalar $J$ is constant under pushforward by the selected-link flow. Formula (3) bounds the Fisher information of the physical positive gauge marginal while retaining the original signed sea in its derivative.

**Ward response.** At fixed $V$ use (1) a first time inside Cauchy–Schwarz:
$$
 \frac{|XS|^2}{\rho}\le\frac{S_{\rm abs}}{\rho}\int |F|Y^2K\,d\mu
 \le R_N\int |F|Y^2K\,d\mu .
$$
Upon integration in $V$, (2) applies *before* doing the remaining $|F|$ integral. Since $F$ is independent of the selected links, the result is at most $R_N z\langle q\rangle_z\sum_e\|X_e\|_{\rm op}^2\int S_{\rm abs}\,dV$. The second use of (1) gives $\int S_{\rm abs}\,dV\le R_NJ$. This bounds the squared $L^2(\rho\,dV/J)$ norm of $(XS)/\rho$ using only one power of $|F|$ in the history integral. For the normalized row differentiate $S/\rho$. The term $(S/\rho)X\log\rho$ costs at most $R_N$ times the square root of (3), since $|S/\rho|\le R_N$ at each $V$. The triangle inequality yields
$$
 \left(\int\left|X(S/\rho)\right|^2\frac{\rho\,dV}{J}\right)^{1/2}
 \le (2+\varepsilon) R_N\left(z\langle q\rangle_z
       \sum_{e\ {\rm selected}}\|X_e\|_{\rm op}^2\right)^{1/2} .
 \tag{4}
$$
The profile $X_e$ is deterministic and may be chosen using the prescribed exterior. A mark depending on the varying selected links would require its own derivative. When $L/\beta^{1/4}\to\infty$, $z\le C\beta$ and the squared profile sum is at most one, the extra factor in (4) costs zero at speed $N/\beta$. At the negative running endpoint $m=-12/(25\beta)$ the upper logarithmic rates for this root-mean-square response are $-29/300$ with only finitely many clover sheets prescribed and $-167/3000$ with every fine temporal link prescribed. The expectation is in the physical conditional law of the selected terminal links at the prescribed exterior. The Ward signs remain open.

[step]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L38-L75

## Finite rotations of the conditioning data

Left-multiply each selected output by a prescribed $Q_e\in SU(2)$ whose two eigenvalues are $e^{\pm i\theta_e}$, $0\le\theta_e\le\pi$. Use a subscript $Q$ for evaluation on this rotated output and write $Z_{\rm noise}(z)=\int_{SU(2)}e^{z\operatorname{tr}_{\mathbf2}(g)/2}\,dg$ for the one-link noise normalizer in half-trace units. At fixed history the Hellinger affinity (integral of the square root of the product of two densities) is exactly
$$
 \int\sqrt{K_Q K}\,dV
 =\prod_{e\ {\rm selected}}\frac{Z_{\rm noise}(z\cos(\theta_e/2))}{Z_{\rm noise}(z)}.
 \tag{5}
$$
Indeed $I+Q_e=2\cos(\theta_e/2)Q_e^{1/2}$ using the half-angle root. At $Q_e=-I$ the half-sum vanishes and the numerator is $Z_{\rm noise}(0)=1$. The half-sum of the two exponents integrates by a Haar translation at each bond. In particular the right side, denoted by $A$ in this paragraph, is independent of all predictions, tags and preceding gauge fields. Since both kernels integrate to one, $\int(\sqrt{K_Q}-\sqrt K)^2dV=2(1-A)$ on every history.

For $u=\sqrt{\rho_Q}$ and $v=\sqrt\rho$, Cauchy–Schwarz at fixed output bounds $|S_Q-S|$ by the product of the $L^2(|F|\,d\mu)$ norms of $\sqrt{K_Q}-\sqrt K$ and $\sqrt{K_Q}+\sqrt K$. By (1) and the triangle inequality the latter is at most $\sqrt{R_N}(u+v)$. Dividing, integrating selected links first using (5), and applying $\int S_{\rm abs}dV\le R_N J$ gives
$$
 \frac1J\int \frac{|S_Q-S|^2}{(u+v)^2}\,dV\le 2R_N^2(1-A).
$$
Apply the same estimate to the vacuum with $|F|$ replaced by $|P|$ and $R_N$ replaced by $1+\varepsilon$. Since $|\rho_Q-\rho|/(u+v)=|u-v|$, this also bounds the observed squared Hellinger distance:
$$
 \frac1J\int (u-v)^2\,dV\le 2(1+\varepsilon)^2(1-A).
$$
Write $R=S/\rho$ for the normalized row. From $|R|,|R_Q|\le R_N$, subtraction over the larger of $u^2,v^2$ gives
$$
 \max(u,v)|R_Q-R|\le
 \frac{|S_Q-S|+R_N|u^2-v^2|}{\max(u,v)}
 \le\frac{2|S_Q-S|}{u+v}+2R_N|u-v|.
$$
Consequently the finite change of the normalized row in the *original* real observed law satisfies
$$
 \left(\int |R_Q-R|^2\frac{\rho\,dV}{J}\right)^{1/2}
 \le \min\left\{2R_N,\;2(2+\varepsilon)R_N\sqrt{2(1-A)}\right\} .
 \tag{6}
$$
No lower likelihood ratio between the rotated and original fields is needed. For $Q_e=e^{tX_e}$ one has $Z_{\rm noise}'(z)/Z_{\rm noise}(z)=\langle q\rangle_z$ and $\lim_{t\to0}(1-A)/t^2=(z\langle q\rangle_z/8)\sum_e\|X_e\|_{\rm op}^2$. Thus (6) recovers the coefficient in (4).

For either complete fitted Ward product take its difference of two ordered raw terms on two independent histories, with their respective fixed exteriors. If $R_N$ bounds each one-history absolute row, (1) holds on the joint history with $R_N$ replaced by $2R_N^2$ and $1+\varepsilon$ by $(1+\varepsilon)^2$. The observed vacuum is the product of the two actual signed vacua. The right side of (5) is the product of the two affinities. Hence (6) applies to the original normalized fitting numerator and determinant and retains their doubled decay exponents. For a real fitted readout, on the set where its magnitude exceeds $h>0$, a reversal of sign requires an absolute difference of at least $h$. Its probability under the original selected-link law is thus at most the square of the right side of (6) for that fitted readout divided by $h^2$. This statement requires a margin at the unrotated data to test its sign there.
