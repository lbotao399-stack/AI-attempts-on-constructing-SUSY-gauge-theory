# Independent review of mesoscopic source pressure and its physical contact

Issue #305, C14/C18, independent adjoint overlap. Human operator Li Botao, internal AI reviewer OpenAI Codex `/root/phase_review`. I checked [the source pressure proof](mesoscopic_source_pressure.md) at Git blob `be822b908f0eb89c412aae1b63e1e7b9b72cfc10`, input main `6cbc514fe0fb456001149c5a37d7fe3a40fe4b30`.

**Vacuum endpoint.** The block size satisfies $\beta^{1/256}/3<L\le\beta^{1/256}$ and eventually divides $b=N/32$. The full thermal side $N/L$ is even. On the fine lattice $B=\max(|D|,\eta)$ with $\eta=\beta^{-1/30}$ commutes with normal $D$. In the determinant of $D+tQ_L^*Q_L$, removing $B^{1/2}$ on each side leaves a contraction plus a rank-$r$ perturbation of norm at most $t/\eta$. At most $r$ singular values can exceed one. Taking the square root of the absolute determinant returns the positive Majorana Pfaffian and gives the multiplier $\det(B)^{1/2}(1+t/\eta)^{r/2}$. The centering factor $(1-x)^{r/2}\le1$ can be kept or bounded above by one. For $x_0=\eta^2$ and $t_0=x_0/(1-x_0)$,
$$
 \frac1r\log\frac{F_N(x_0)}{Z_0}
 \le \frac C{12} L^4\beta^{-1/40}+\frac12\log(1+t_0/\eta)\longrightarrow0 .
$$
The lower bound is zero by pointwise positivity of the source coefficients. The pressure estimate used here concerns the pure fine capped singular product in **original massless vacuum units**, with no terminal rank in its error. The absolute bare gauge upper tail in [the source action-range proof](massless_source_action_range.md) follows directly from its gauge-to-vacuum comparison and exponential tilt of the bare gauge density. It also gives the tail for any $0\le F_U\le1$ without a growing factor from a word bound.

**All admitted sectors on the comparison shell.** The [centered residue](terminal_quadratic_response.md) uses a coisometry compatible with chirality and the antiunitary and an even thermal lattice. It is a finite-dimensional identity at each cutoff. Its proof first gives zero on fields with undetected fine kernels. Otherwise the determinant lemma at a positive fine regulator retains the exact positive residue on $Q_L\ker D$; on the complement chirality and the antiunitary pair every positive terminal skew singular value into quartets. The fine zero-center index gives $4\mid d$, $d=\dim\ker D$. Thus the polynomial at the actual growing rank has nonnegative coefficients, and its ratio at two positive strengths has the exact scalar $d\log(x/x_0)/(2r)$ in the per-coordinate logarithm. All $r$ padded singular slots carry the factor $1/(4r)$ in (3). This argument does not use a rank-independent bound on the coefficients of the finite polynomial.

The [carry filling](carry_loop_filling.md) supplies the **deterministic** squared-link-chord estimate $C(b^{-1}+(E/V)^{1/5})$ before taking the fine Laplacian form, including the $4V/b$ external edges. The different exponent $1/4$ requires microscopic translation invariance and is unnecessary here. Use of the actual hierarchical paths makes $Q_L$ the constant row matrix up to a coarse unitary change of frame. The uniform Wilson gap and the divided difference bound for its Hermitian sign give the fine squared Hilbert–Schmidt comparison pointwise on the shell. At probe mass $m=L^{-4}$ its two massive inverses cost $m^{-4}$ after squaring; compression and scaling cost $L^{-2}V/(N/L)^4=L^2$. Removing singular values of this difference larger than $1/L$ therefore deletes relative rank at most
$$
 C L^{20}(b^{-1}+\beta^{-1/5})\le C' L^{-4}.
$$
The [fine mode count](plaquette_low_mode_count.md) costs $C L^4(L^{-8}+N^{-4}+\beta^{-1})\le C'L^{-4}$ on each of the interacting and free bands through $L^{-2}$. Replacing the fine zero block with the pseudoinverse costs only part of this discarded rank. Compression onto $(Q_L\ker D)^\perp$ changes rank by at most $2d$ after extension to the row space. Since $d/r\le CL^{-4}$, removing the explicit kernel term costs at most $C L^{-4}\log\beta$ even on a component with $p_0=0$. The rank comparison also costs at most this amount, since its test function increases from zero to $2\log(x/x_0)$. The norm remainder costs $3(\lambda+Lx_0)/L$. Uniformity on this same shell allows exponentiation before gauge integration. Zero weights on undetected fields agree at both strengths.

**Free value and source-degree law.** In the free thermal Fourier basis the coefficient products are squared sinc factors from the two block averages. Coisometry gives sum one at each finite $L$. The centered fine inverse divided by $L$ tends at each nonzero alias $q$ to $-2i\gamma\cdot q/|q|^2$. The tail past alias radius $J$ has operator norm at most $C/J$ uniformly. The real Euclidean Clifford vector in the limit therefore gives precisely the stated scalar $s(p)$ at each of twelve spin-color slots; dividing by $r=12(N/L)^4$ cancels that multiplicity. Near zero the bound $C/|p|$ and the shifted-grid point count $C(N/L)^4s^4$ for radii above the smallest grid distance give uniform integrability of $\log(1+C_\lambda/|p|^2)$. This verifies the integral in (1) with its factor $1/4$. The physical top uses $x=2/(L+1)$; the exact factor $[(1+L^{-1})/2]^{r/2}$ contributes $-(\log2)/2$ after dividing its logarithm by $r$ and taking the limit.

At fixed positive limiting $\lambda$, multiplying $x$ by $e^{h/2}$ multiplies each degree-$2j$ term by $e^{hj}$. Applying (1) to numerator and denominator gives the limiting log generating function divided by $r$. Its derivative at zero is the displayed mean-density integral because $0\le y/(1+y)\le1$. Each fixed positive deviation has a strictly negative Chernoff exponent for sufficiently small $h$ of the appropriate sign. This remains valid along $\lambda=2L/(L+1)\to2$. No convergence of the finite second derivative is required.

### A strict upper bound for the uncentered physical top

The integral in (1) also gives the sign after restoring the physical contact. Put $w(q)=\prod_{\mu\ {\rm axes}}[\sin(q_\mu/2)/(q_\mu/2)]^2$. The sum of its limiting nonnegative alias weights is at most one. Cauchy–Schwarz in the alias sum and unfolding the Brillouin cube yield
$$
 \int s(p)^2\frac{d^4p}{(2\pi)^4}
 \le4\int_{\mathbb R^4}\frac{w(q)}{|q|^2}\frac{d^4q}{(2\pi)^4}
 =\frac1{\pi^2}\int_{\mathbb R^4}
    \frac{\prod_{\mu\ {\rm axes}}(1-|z_\mu|)_+}{|z|^2}\,d^4z .
$$
The inverse Fourier transform of $w$ is the displayed product of triangular functions: each one-dimensional factor is the autocorrelation of the unit interval indicator. For the other factor integrate the heat kernel $(4\pi t)^{-2}\exp[-|z|^2/(4t)]$ over $t>0$ to get $(4\pi^2|z|^2)^{-1}$. The nonnegative integrands justify this identity by Tonelli. The product of triangular functions is at most one and has total mass one. Let $R$ be the radius of the centered four-ball of unit volume, so $R^2=\sqrt2/\pi$. Inside that ball the missing mass of the triangular density is weighted by $|z|^{-2}\ge R^{-2}$; the equal excess mass outside is weighted by at most $R^{-2}$. The upper bound is therefore at most $\pi^{-2}\int_{|z|\le R}|z|^{-2}d^4z=R^2$. Concavity of the logarithm now gives, for the integrated original top word at this intermediate width,
$$
 -\frac{\log2}{2}
 <\lim_{N\to\infty}\frac1r\log\frac{Z_{\rm top}(L)}{Z_0}
 \le\frac14\log\!\left(\frac{1+4\sqrt2/\pi}{4}\right)<0 .
$$
The strict lower bound follows because the $n=0$ term of $s(p)$ has norm diverging as $2/|p|$ near zero, while the other aliases are uniformly bounded there. Thus the uncentered top ratio decays exponentially in this growing rank. I accept the reviewed pressure and degree conclusions on the stated mesoscopic sequence; the fixed physical-resolution source ratio remains open.
