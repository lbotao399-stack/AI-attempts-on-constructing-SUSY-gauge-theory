# Source pressure relative to the original massless vacuum at growing block width

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap C14/C18, input main `6cbc514fe0fb456001149c5a37d7fe3a40fe4b30`. Li Botao, operator. OpenAI Codex, derivation. The comparison between positive strengths was suggested by Codex reviewer `thermal_scope`. The estimate below includes the zero-strength endpoint.

Use the thermal torus, half-overlap $D$ and transported block rows of the [two-ended spectrum](mesoscopic_gluino_spectrum.md). Here take $L$ to be the largest ternary power at most $\beta^{1/256}$. Its physical width $L/N$ tends to zero and its rank is $r=12(N/L)^4$. For dimensionless strength $x\in[0,1)$ use the original centered polynomial at these rows,
$$
 F_U(x)=(1-x)^{r/2}\operatorname{Pf}
       \big(C[D+xQ_L^*Q_L/(1-x)]\big).
$$
Here $U$ is the field of fine links, $C$ the fine charge matrix, and $F_N(x)$ the integral of $F_U(x)$ with the original gauge weight $d\mu_\beta$. Thus $F_N(0)=Z_0$ is the original massless vacuum including its Majorana Pfaffian. For fixed $\lambda\ge0$, the pressure per retained coordinate is
$$
 \lim_{N\to\infty}\frac{1}{r}\log\frac{F_N(\lambda/L)}{Z_0}
 =\frac14\int_{[-\pi,\pi]^4}\log\big(1+\lambda^2 s(p)^2\big)
                      \frac{d^4p}{(2\pi)^4},                          \tag{1}
$$
where $s(p)$ is the norm of the limiting centered free block symbol at momentum $p$. For $p\ne0$ it is
$$
 s(p)=2\left|\sum_{\substack{n\in\mathbb Z^4\\\text{Fourier aliases}}}
       \frac{p+2\pi n}{|p+2\pi n|^2}
       \prod_{\mu\ {\rm axes}}
       \left[\frac{\sin((p_\mu+2\pi n_\mu)/2)}
                   {(p_\mu+2\pi n_\mu)/2}\right]^2\right|.
$$
Continuous values are used for vanishing sine arguments. The integral is insensitive to the value at the single pole. At $x=2/(L+1)$ the *uncentered physical top word*, integrated and divided by $Z_0$, has limiting log per coordinate equal to the right side of (1) at $\lambda=2$, minus $(\log 2)/2$. This restores the exact scalar $[(1+L^{-1})/2]^{r/2}$. The limit measures an extensive source free energy at this intermediate resolution.

## The base of the comparison

Set $\eta=\beta^{-1/30}$ and $x_0=\eta^2$, and cap every singular value of $D$ from below at $\eta$ to form $B=\max(|D|,\eta)$. Then $p_\eta^{\rm cap}=\det(B)^{1/2}$ satisfies
$$
 \frac{1}{Z_0}\int p_\eta^{\rm cap}\,d\mu_\beta\le
          \exp(C V\beta^{-1/40}),\qquad V=N^4.
$$
This follows from the capped estimate on the energy shell, the exponential pure gauge tail and the vacuum lower bound in the [massless relative pressure proof](massless_relative_pressure.md). Put $t_0=x_0/(1-x_0)$. Conjugating $D+t_0 Q_L^*Q_L$ on both sides by $B^{-1/2}$ leaves a contraction plus a matrix of rank at most $r$ and norm at most $t_0/\eta$. Its largest $r$ singular values cost at most $1+t_0/\eta$ each and the remaining ones are at most one. Since $F_U$ has nonnegative coefficients, this gives the integrated bounds
$$
 0\le\frac1r\log\frac{F_N(x_0)}{Z_0}
 \le \frac C{12}L^4\beta^{-1/40}
           +\frac12\log(1+t_0/\eta)\longrightarrow0 .                 \tag{2}
$$
The first exponent is at most $\beta^{1/64-1/40}$. This is the step that fixes the additive constant at zero bare mass.

## Uniform comparison on the energy shell

It suffices to treat fixed $\lambda>0$, also allowing a sequence converging to it. Take $N$ sufficiently large that $x=\lambda/L>x_0$. On the shell $S_W/(4V)\le A/\beta$, with a sufficiently large fixed $A$, the deterministic carry bound of the [row filling proof](carry_loop_filling.md) bounds the squared link discrepancy per site in the side-$b$ rooted frame by $C(b^{-1}+\beta^{-1/5})$. The same argument as (3) in the [two-ended comparison](mesoscopic_gluino_spectrum.md) therefore gives a **pointwise** bound on the squared Hilbert–Schmidt discrepancy per fine coordinate. In the proof there, the positive probe mass $L^{-4}$ costs $C L^{18}(b^{-1}+\beta^{-1/5})$ in squared Hilbert–Schmidt norm per coarse coordinate. Truncating this difference at $1/L$ costs rank fraction at most $C L^{20}(b^{-1}+\beta^{-1/5})\le C L^{-4}$. Counting the two fine bands $|D|\le L^{-2}$ and $|D(1)|\le L^{-2}$ also costs at most $C L^{-4}$ on this shell by the [plaquette count](plaquette_low_mode_count.md).

At a field with $d=\dim\ker D$ for which $Q_L$ detects the whole kernel, take the operator
$$
 L^{-1}Q_L[D^+-(1-\Pi_0)]Q_L^*
$$
compressed to the orthogonal complement of $Q_L\ker D$ and extended by zero on this image. Here $D^+$ is the inverse off the fine kernel, zero on it, and $\Pi_0$ projects onto that kernel. Switching to the pseudoinverse affects only the discarded fine band in the comparison to the probe. The final orthogonal compression and zero extension cost rank fraction at most $2d/r\le C L^{-4}$. Hence the singular values of this operator and of the free $K_L(1)$ differ by a perturbation of norm at most $3/L$ and a perturbation of rank fraction at most $CL^{-4}$ in the matrix comparison. These bounds hold uniformly, including nonzero index. At an undetected field $F_U(x)=F_U(x_0)=0$; the integrated comparison below includes such fields.

Write $k_i$ for the singular values of the extended scaled operator with all multiplicities. The original [kernel residue and quartet factorization](terminal_quadratic_response.md) give on detected fields
$$
 \frac1r\log\frac{F_U(x)}{F_U(x_0)}
 =\frac d{2r}\log\frac{x}{x_0}
  +\frac1{4r}\sum_{\substack{1\le i\le r\\\mathrm{singular\ slots}}}
  \log\frac{1+\lambda^2 k_i^2}{1+(Lx_0)^2 k_i^2}.                    \tag{3}
$$
All $d$ inserted zeros in this list have zero logarithm. The real function of $k_i\ge0$ in (3) increases from zero to $2\log(x/x_0)$, and its Lipschitz constant is at most $\lambda+Lx_0$. Interlacing changes its empirical mean by at most its full variation times the removed rank fraction, by integrating the difference of tail fractions against its derivative. The small operator perturbation changes the mean by at most $3(\lambda+Lx_0)/L$. Thus replacing all slots in (3) by free ones and dropping its first term costs at most $C_\lambda(L^{-1}+L^{-4}\log\beta)$, uniformly on the shell.

At free coarse momentum $p$ the finite alias weights are the geometric sums of the [free count](mesoscopic_gluino_spectrum.md). The nonnegative weights sum to one, and each scaled multiplier at $q=p+2\pi n$ has norm at most $C/|q|$. The tail from $|n|>J$ is bounded by $C/J$. The same bound passes to the limiting weights by finite partial sums and their total mass bound one. Termwise convergence on a fixed finite alias set is uniform on closed sets away from $p=0$. This gives uniform convergence there to a Clifford multiplier with all twelve singular values $s(p)$. At the shifted thermal grid's nearest points to zero, the free norm is bounded by $C/|p|$. The logarithmic integrand in (3) is therefore bounded by $\log(1+C_\lambda/|p|^2)$ there. For dyadic radii $s$ from $\epsilon$ down to the smallest grid distance $\pi/M$, $M=N/L$, the number of grid points with $|p|\le s$ is at most $C M^4 s^4$. Summing the annuli gives a bound $C_\lambda\epsilon^4(1+|\log\epsilon|)$ for their normalized contribution, uniformly in $M$. As $Lx_0\to0$, the free empirical mean in (3), including its factor $1/4$, tends to the right side of (1).

On the complement of the shell both centered densities are at most one. Indeed $D$ is a contraction and adding $xQ_L^*Q_L/(1-x)$ costs at most $(1-x)^{-1}$ on each of the largest $r$ singular values, canceled by the Pfaffian prefactor. The [absolute gauge tail](massless_source_action_range.md) outside the chosen upper shell is at most $e^{-2V}Z_0$. Both full integrals are at least $Z_0$. Thus replacing each integral by its shell integral changes its log by at most $2e^{-2V}$ eventually. The uniform multiplicative comparison obtained by exponentiating (3) integrates on the shell. Dividing its log by $r$ and using (2) proves (1).

## Fluctuations of the source degree

At positive $x=\lambda/L$ let $j$ label the term of degree $2j$ in $F_U(x)$, sampled with its exact normalized joint gauge and degree weight. The degree counts quartets and includes the zero-mode contribution $d/4$. Its moment generating function at real $h$ is $F_N(e^{h/2}x)/F_N(x)$. At fixed $\lambda>0$, $j/r$ concentrates at
$$
 \frac14\int_{[-\pi,\pi]^4}
     \frac{\lambda^2s(p)^2}{1+\lambda^2s(p)^2}\frac{d^4p}{(2\pi)^4}.
$$
For a fixed positive deviation the probability is at most $2e^{-c r}$ for some $c>0$ at all sufficiently large $N$. Indeed the scaled log generating function converges at each $h$ by (1); its derivative at zero is the displayed integral by bounded differentiation. Exponential Markov with sufficiently small fixed positive and negative $h$ gives the two tails. This includes the physical strength $\lambda=2L/(L+1)$ by the same positive-limit comparison. The result controls pressure per coordinate on this shrinking physical scale. The fixed physical terminal source requires an absolute bound on the full ratio.

Signed by OpenAI Codex.
