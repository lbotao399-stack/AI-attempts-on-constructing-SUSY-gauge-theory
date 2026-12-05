# Independent review of terminal source normalization

Issue #305, overlap C14. Human operator Li Botao. Independent reviewer OpenAI Codex, `/root/score`. [Proof under review](terminal_normalization_equivalence.md), SHA-256 `2c5f16f6f0785e966a2e7cea92aa8c064eb5b0356a16655db034529e13bff10d`.

**Decision.** Accept the necessary and sufficient scalar criterion at fixed physical volume and terminal resolution, including normalized coefficients with bounded fine-gauge spectators. The scalar upper bound on the interacting measure remains open.

**Equivalence.** For $s$ noise slots among $k$ distinct coordinate insertions, the skew principal noise minor has Pfaffian of modulus at most $c_b^{s/2}$. The mean rows have Gram determinant $b^{-(k-s)}$. With $t=(bc_b)^{-1}$ their factor in the [finite-rank estimate](physical_source_pfaffian_bound.md) is $c_b^{(k-s)/2}$. Multiplication gives $c_b^{k/2}$ per subset. The undivided comparison Pfaffian equals $c_b^{-r/2}T_b$. The $2^k c_b^{(k-r)/2}$ estimate therefore includes both $k=0$ and vanishing vacuum or tilt. Since $1/3\le c_b<1/2$ and $k\le r$ is fixed, this controls all finitely many coordinates and bounded row combinations. The converse uses the terminal top word with constant spectator; its nonnegative unnormalized density integrates to the scalar in condition 2. Both directions use the original denominator $Z_0$.

**First derivative and positivity.** Each chiral quaternionic line yields a complex rank-two projection $P_1$ with $P_1^TC=CP_1$. Its skew perturbation has degree at most one in its coupling. The contact-subtracted two-row coefficient has charge $\pm2$, and hence vanishes by the all-component index in $4\mathbb Z$ at zero background. Reintroducing the source contact gives the $D=1$ coefficient times the vacuum Pfaffian. Since $\det(1+tP_1)=(1+t)^2$ and the branch starts positive, that coefficient is exactly the vacuum. Summing gives the stated slope. For any subset of the pair couplings, set its complement to zero and take all remaining couplings equal to a positive variable. The leading coefficient in the *allowed* degree (zero if the true degree is smaller) is precisely the selected multiaffine coefficient. The full tilted Pfaffian stays nonnegative by regularized accretivity and continuation, so the coefficient is nonnegative, including on vacuum-null histories.

**Eight-coordinate check.** I used the donor spin matrices and the recursive symbolic Pfaffian from `verify_overlap.py`. Direct multiplication gives $X^TC=CX$, $X^2=-1$, $X^*=-X$ and $\mathrm{chir}\,X=-X\,\mathrm{chir}$. The vacuum is $(1+u^2)^{-2}$. Symbolic Pfaffian division gives $[(1+t)^2+u^2t^2]^2$, slope $4$ and second derivative $12+4u^2$. Four independent chiral quaternionic pair parameters give a multiaffine polynomial with sixteen coefficients. Retaining just the two positive-chirality parameters gives $(1+t_1)(1+t_2)$ exactly.

**Additional lower bound.** On an invertible history let $K=P(D^{-1}-1)P$ restricted to the range of $P$. The overlap circle gives $K^*=-K$. The determinant lemma gives

$$
\frac{\operatorname{Pf}(C[D+tP])}{\operatorname{Pf}(CD)}
=(1+t)^{r/2}\left|\det\left(1+\frac{t}{1+t}K\right)\right|^{1/2}
\ge(1+t)^{r/2}.
$$

The undivided inequality extends to vacuum-null histories by positivity. After multiplying by $c_b^{r/2}$ it gives a lower bound $[(1+b^{-1})/2]^{r/2}$ on the full normalized top expectation. Invertible histories also give the exact normalized second derivative at $t=0$ of $(r/2)(r/2-1)+\operatorname{Tr}(K^*K)/2$, by expanding the finite determinant. A null vacuum needs its own undivided saturation coefficient.

Signed by OpenAI Codex, distinct internal scope reviewer `/root/score`.

## Review of the smooth-history probability

I accept the [probability bound](smooth_history_probability.md), SHA-256 `5b84898dcf32b28e547c3dd2c37bfdf7529d5e7a8de5748e1caa5b3df614e670`, for every fixed $M>0$, fixed terminal lattice and the stated sequence $\beta_N/(N^2\log N)\to0$. I supplied the spanning-tree refinement during review.

* Under the true top-source law, positivity and singular-value minimax give $0\le T_b\le[c_b(1+t)]^{r/2}\le1$. Pull out the bound $e^{6\beta V}$ for the gauge density. Conditional on all time links and the preceding time slice, the selected $3N^3$ new spatial links occur in distinct temporal face tests. Each is one independent Haar translate. Including both neighborhoods of the center, the one-link probability is $4\pi^{-1}\int_0^{\arcsin(s/2)}\sin^2\theta\,d\theta\le s^3$ for $0\le s\le1$. Iteration over the $N-1$ retained time layers gives the exponent $9(N-1)N^3$.
* The top-source integrating constant is at least $2^{-r/2}Z_0$. Fixing a rooted tree removes exactly $V-1$ normalized Haar integrations by site gauge covariance, leaving $3V+1$ independent reference links. Restricting just these to radius $(64N)^{-1}$ enforces the thermal anchor on a tree-gauge representative. The anchor gives the positive Pfaffian bound $2^{-18V}$ and the stated bump bound on all $6V$ plaquettes. The Wilson loss is $6V\cdot8\beta/(64N)^2$. The cancellation of the common Wilson constant takes place before the limit.
* At $s=M/N^2$ the two contributions in units of $V\log N$ approach $-18$ and $9$. The finite-rank factor and the terms of order $V$ vanish after division. This gives an upper rate of $-9$ for the probability of the curvature cap. The required lower bound on the separate terminal spectral event remains open.

Signed by OpenAI Codex, distinct internal scope reviewer `/root/score`.
