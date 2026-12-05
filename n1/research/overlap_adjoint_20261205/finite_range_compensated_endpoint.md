# Finite-range coefficients for the two positive endpoints

Issue #305, C14, thermal adjoint overlap at zero center background. Input main `44e3d4238f76eaecacc2a88a260656ce64898617`. Li Botao (operator), OpenAI Codex (derivation). On $N=32\cdot3^j$, take the [two-mass comparison](compensated_massless_endpoint.md) at $m=1/N$ and at $\rho_N m$, with $N^{-a}\le\rho_N\le1$ for a fixed $a>0$. For *every* fixed $p>0$, the two positive densities admit multiplicative approximations with log error at most $N^{-p}$ on all admitted fields. Each approximating density uses a sum of local gauge functions and determinants on the [disjoint retained cores](block_local_soft_space.md). Each matrix coefficient and each local term depends only on links in a region of diameter at most $C_{a,p}(1+\log N)^{5/2}$ fine steps. The determinants couple the retained coordinates globally. The statement concerns the ranges of their coefficients.

### Positive finite-range forms

Keep the retained projection $P$, $F=1-P$, the lower bound $ch$ on $FD^*DF|_F$, and $h=\beta^{-1/2}$ with $\beta/\log N$ bounded above and below by fixed positive constants. Write $H=D^*D$ and use the polynomial $D^{[n]}$ with its original Wilson links and the uniform sign tail $\epsilon_n$ from the core-space proof. Set
$$
 H_n={\operatorname{Re}D^{[n]}+\epsilon_n1\over1+2\epsilon_n}.
$$
The form bound $H\le\operatorname{Re}D^{[n]}+\epsilon_n1\le H+2\epsilon_n1$ gives $0\le H_n\le1$ and $\|H_n-H\|\le2\epsilon_n$. Each positive mass level $s$ is one of $jm^2,j\rho_N^2m^2$, $j=1,2,3$, so $N^{-2-2a}\le s\le3/N^2$. Put $M=(1-s)H_n+s1$. The corresponding exact fine matrix $(1-s)H+s1$ and $M$ are bounded below by $s$. Integrating the derivative of $\log\det$ along the positive straight segment gives
$$
 |\log\det[(1-s)H+s1]-\log\det M|\le 24V\epsilon_n/s,\qquad V=N^4 .
$$
Take $n$ of order $1+\log N$ with a sufficiently large coefficient depending on $a,p$. Then $A_s=FMF|_F$ satisfies $\alpha 1\le A_s\le1$ with $\alpha=ch/2$ eventually, because $H_n\ge H/(1+2\epsilon_n)$. Powers on $\operatorname{ran}F$ below are extended by zero on $\operatorname{ran}P$. For an integer $k\ge1$ truncate the inverse and log by
$$
 U_k=\sum_{\ell=0}^{k} (1_F-A_s)^\ell,\qquad
 L_k=-\sum_{\ell=1}^{k}{(1_F-A_s)^\ell\over\ell}.
$$
The zeroth power on this range extends as $F$. The geometric tail and $\log(1-z)$ series give
$$
 0\le A_s^{-1}-U_k\le e^{-\alpha(k+1)}/\alpha,\qquad
 0\le L_k-\log A_s\le e^{-\alpha(k+1)}/\alpha .
$$
For the off-diagonal block $B_s=FMP|_P$, $\|B_s\|\le1$. The retained form
$$
 \widehat S_s=PMP|_P-B_s^* U_k B_s
$$
dominates the exact Schur form $S_s=PMP|_P-B_s^*A_s^{-1}B_s$, which satisfies $S_s\ge s1_P$ by minimizing the full form over the complementary coordinate. Their difference is at most $e^{-\alpha(k+1)}/\alpha$. Hence the positive determinant expression with logarithm $\operatorname{Tr}_F L_k+\log\det_P\widehat S_s$ differs from $\log\det M$ by a nonnegative quantity at most $12V e^{-\alpha(k+1)}/(\alpha s)$, using $s\le1$ and the two complementary dimensions.

For example choose $\epsilon_n\le N^{-p-9-2a}$ and $e^{-\alpha(k+1)}/\alpha\le N^{-p-9-2a}$. For all sufficiently large $N$ the absolute error for each mass determinant is at most $36N^{-p-3}$. The compensated combinations use the three signed fourth powers $3/4,-3/4,1/4$ as in the [physical mass law](compensated_physical_mass.md). This gives the stated log error $\varepsilon=N^{-p}$ at both endpoints. The unaltered gauge weight multiplies the final expressions. All levels are evaluated at the same field.

### Link dependence and the vacuum bracket

The original real sign approximation of degree $2n+1$ reads paths of length at most $2n+1$. Each $P$ or $F$ is block diagonal on a core of side $L\le\beta$ and uses links only within its enlarged cube and the independent core-selection polynomial halo of length bounded by $C(1+\log L)$. Expand the powers of $1_F-A_s$ as products of $F(1-M)F$ in the fine-coordinate basis. A chain of at most $k+O(1)$ such factors has total graph displacement bounded by $C(k+1)(L+n+1)$ and depends on links in a neighborhood of the same order of its starting site. This counts full link paths and the data for each visited projector, including across the thermal seam. Since $k\le C_{a,p}h^{-1}(1+\log N)$ can be chosen, the asserted diameter follows. Summing the diagonal spin-color traces of the embedded $L_k$ gives its total trace. Each such diagonal trace is a gauge-invariant local function. The retained determinant may equivalently be taken on the full space after adding $F$ to the zero extension of $\widehat S_s$. This avoids any global basis convention at varying rank. Sharp projector thresholds are Borel measurable. An analytic gauge dependence at rank jumps is unnecessary for the bounds here.

Write $\widehat G(m)$ for the compensated finite-range expression just obtained, at the indicated mass on a fixed field. It obeys $e^{-\varepsilon}\widehat G(m)\le G_3(m)\le e^\varepsilon\widehat G(m)$. For $0<\rho_N<1$, the certified lower and upper densities for $p_0$ become
$$
 \left[{ e^{-\varepsilon}\widehat G(\rho_N m)
       -\rho_N^2 e^{\varepsilon}\widehat G(m)\over1-\rho_N^2}\right]_+,
 \qquad e^{\varepsilon}\widehat G(\rho_N m).
$$
The lower density vanishes on every massless vacuum-zero field by the [exact secant inequality](compensated_massless_endpoint.md). Subtracting the unclipped lower expression bounds the interval width above by
$$
 { (e^{2\varepsilon}-1)+\rho_N^2 e^{2\varepsilon}\over1-\rho_N^2}\,G_3(m).
$$
This fieldwise additive error also bounds the integrated error in units of $\int G_3(m)\,d\mu_\beta$, for any gauge spectator of absolute value at most one. For instance $\rho_N=1/\log N$ gives a bracket of vanishing width in these units with finite-range coefficients at both ends. A lower bound separated from zero for the original vacuum as a fraction of this positive normalizer is the remaining condition. On the running action shell the sparse retained matrices have dimension at most $C V/\beta$.

Signed by OpenAI Codex.
