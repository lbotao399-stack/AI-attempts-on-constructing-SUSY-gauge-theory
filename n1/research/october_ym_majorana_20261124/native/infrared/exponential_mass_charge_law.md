# The charge law and the massless limit at exponentially small scalar mass

For Li Botao, OpenAI Codex. Use the periodic unshifted adjoint Majorana operator and either native gauge action at $\beta=\log N/K$, with $K>0$, physical period $\ell$, $a=\ell/N$, $3\mid N$ and $V=N^4$. Write $Z_0$ for the original massless partition, $Z_{m,q}$ for the true scalar-mass partition in integer charge $q$, and $Z'_{q}=\lim_{m\downarrow0}m^{-2|q|}Z_{m,q}$ at each cutoff. Here $m$ is in fine-cell units. If $m_N>0$ and $-V^{-1}\log(m_N/a)\to\gamma>0$, then for every fixed integer $q$,

$$
 \lim_N V^{-1}\log(a^{2|q|}Z'_q/Z_0)=0,\qquad
 \frac{Z_{m_N,q}}{m_N^{2|q|}Z'_q}=1+O_q\!\left(e^{-2\gamma V+o(V)}\right).
 \tag{1}
$$

The probability of the integer charge has a good large-deviation principle at speed $V$ with rate $2\gamma|q|$. Let $\mu_{m_N}$ and $\mu_0$ be the normalized massive and massless gauge laws, and $\mu'_{q}$ the normalized primed measure on fields with precisely $4|q|$ zero modes and charge $q$. For probability measures take total variation to be the supremum of the absolute probability difference over measurable sets. Then

$$
 \lim_N V^{-1}\log\|\mu_{m_N}-\mu_0\|_{\rm TV}=-2\gamma,
 \qquad
 \|\mu_{m_N}(\,\cdot\mid q)-\mu'_q\|_{\rm TV}
 \le e^{-2\gamma V+o_q(V)} .                                           \tag{2}
$$

These results also hold with any fixed continuous strictly positive physical gauge stiffness multiplying $\beta$ cell by cell.

**Finite polynomial in the low quartets.** On each real field remove all fine singular energies of the unshifted Dirac operator at most one from the positive heat weight. The nonzero singular states in this interval occur in quartets, one quaternionic line in each chirality, and the complex dimension of the kernel is $4h$ for some integer $h\ge |q|$. At squared fine mass $u$ the factors removed therefore give the real polynomial

$$
 u^h\prod_{\substack{0<\sigma\le1\\\mathrm{nonzero\ quartets}}}(\sigma^2+u).
$$

Multiply it by the zero-mass limit of the complementary factor to obtain $P_U(u)$. All its coefficients are nonnegative. The [squared-mass heat derivative](../../../../sector_mass_matching.md) gives on the whole admissible domain, for $0<u\le1$,

$$
 e^{-CVu}P_U(u)\le\mathcal W(\not D+\sqrt u)\le e^{CVu}P_U(u).
 \tag{3}
$$

Indeed subtract the derivative of the log of each removed factor. The short-time subtracted derivative on $(0,1)$ costs $CV$. For each of at most $CV$ low complex states the long-time derivative after removing its pole costs at most $1/4$, since $|1-e^{-x}|/x\le1$. The high tail is bounded by $\operatorname{Tr} e^{-\not D^\dagger\not D}/4\le CV$, using its fine energy greater than one. This bounds the logarithmic derivative of the complementary factor absolutely by $CV$ down to $u=0$. In (3) the constant term of $P_U$ is the true vacuum weight, and $[u^{|q|}]P_U$ on charge $q$ is the true minimal-kernel density, zero on every larger kernel. Dominated convergence for fixed $N$ follows from (3), positivity, and integrability at $u=1$.

The original [vanishing scalar-mass pressure](full_site_source_scalar_mass.md) at the reference fine mass $a$ gives $Z_a/Z_0=e^{o(V)}$ for all the stated stiffnesses. By (3), $Va^2=o(V)$ and the nonnegative coefficients,

$$
 Z_0\ \le\ \int P_U(a^2)e^{-\beta S_g}\,dU\ \le\ e^{o(V)} Z_0.       \tag{4}
$$

Here and below $e^{-\beta S_g}$ includes the specified spatial stiffness if present. In particular (4) proves the upper in the first part of (1) for every fixed $q$.

**A lower in each fixed charge.** Put $k=|q|$. For $k=0$ one has $Z'_0=Z_0$. For $k=1$ the [separated physical quartet](physical_quartet_pressure.md) gives the strict lower with logarithm $o(V)$ for each sign. For $k\ge2$ take the fixed smooth irreducible (anti)self-dual charge-$q$ connection constructed for every such $k$ in [the higher-charge trial](higher_charge_action_gap.md). In the opposite chirality the squared Weyl operator is the covariant Laplacian. A parallel adjoint spinor would give a parallel color vector, excluded by irreducibility. Thus the kernel has exactly $4k$ complex dimensions. The fixed smooth sampling theorem gives the same dimension on all fine samples $U_*$ and a positive complementary gap in physical units.

Use the open tree section, restricted Gaussian coordinates $A$, and holomorphic radii $U_e(z)=U_{*,e}\exp(zA_e)$ of [the prescribed smooth-trial pressure lower](physical_quartet_pressure.md). Denote by $D_{\rm site}(z)$ its site Schur operator. At this fixed trial, let $p_*=2^{-6V}|\det{}' D_{\rm site}(0)|^{1/2}$, where the prime omits its $4k$ zeros. Consider the coefficient of $r^{2k}$ in the normalized Pfaffian of the actual scalar site source, whose matrix before multiplication by charge conjugation $C$ is

$$
 \frac r2 I+\frac{2-r}{4}D_{\rm site}(z).
$$

Divide the Pfaffian by $\operatorname{Pf} C$, with the continuous positive Majorana orientation. This is the [exact full-site determinant](full_site_source_scalar_mass.md). The coefficient is holomorphic in $z$ for $|z|\le3$. At $z=0$ its modulus equals $p_*$ by the $4k$ zeros and the normality of the real site operator. For real radii the gauge field remains in sector $q$. The coefficient is nonnegative there: at the minimal kernel it is the first term of the positive site weight at small positive $r$, and at a larger kernel it vanishes. With the gapped lift factor $\mathcal W(L)$ restored it equals the continuum primed weight times the square root of the determinant of the compressed $B^\dagger B$ on that kernel. Since the original average $B$ is a contraction, this real density is bounded above by the original scalar primed density including on the larger kernels.

For clarity, its complex bound is relative to $p_*$. On these radii the complex link perturbation has supremum $\delta=o(1)$ and $\|D_{\rm site}(z)-D_{\rm site}(0)\|\le C\delta$ by the uniform gapped lift. On $|r|=a$ the displayed site mass matrix differs from $D_{\rm site}(0)/2$ by norm at most $C(\delta+a)$. The positive singular values $s_j$ of the trial site operator obey $\sum_j s_j^{-1}\le C_q V$ by its fixed smooth physical gap, the two-sided small singular-value comparison and the smooth counting bound. Indeed below fixed fine energy the count is $C_q[1+(Ns)^4]$ and the least positive energy is at least $c_q/N$; partial summation gives the asserted bound. Multiplying the singular-value perturbation uppers, including the $4k$ omitted roots, bounds the normalized Pfaffian by $p_*\exp[C_q V(\delta+a)+O_q(1)]$ for large $N$. Cauchy's coefficient bound costs the additional factor $a^{-2k}=e^{o(V)}$. Thus the real coefficient at the center has modulus $p_*$ and its supremum on the fixed complex disk is $p_*e^{o(V)}$.

The shrinking-interval interpolation in the [native massless pressure proof](native_massless_source_pressure.md) now gives integrated coefficient at least $p_*e^{-o(V)}$ over its real radii near one. Its interval may be chosen to shrink slowly enough that the logarithm of the supremum ratio times the logarithm of the reciprocal interval width is $o(V)$. The Gaussian coordinate dilation loss is then $e^{-o(V)}$. All other bounds there depend on the trial's fixed smooth connection: each internal trial link in its box tree frame is within $O_q(l^2/N^2)$ of identity, the inter-box links are compared in the fixed reference local frames, and every real radius stays admissible. The real gapped heat factors change by $e^{o(V)}$. The primed trial and flat matter constants have log ratio $o(V)$ by the fixed-positive-mass comparison followed by mass removal in [the smooth-trial proof](physical_quartet_pressure.md): the nonzero spectrum at either reference has a gap $c_q/N$ and inverse-square long-heat sum at most $C_q V$, and the kernel dimension is fixed. Integrating the lower over those same restricted Gaussian gauge coordinates yields $Z'_q/Z_0\ge e^{-o(V)}$. The factor $a^{2k}$ has vanishing intensive logarithm. This proves (1)'s first claim at all fixed charges and all stated stiffnesses.

**Mass removal and normalization.** Set $x=(m_N/a)^2=e^{-2\gamma V+o(V)}$. On charge $q$ all powers of $P_U$ below $u^k$ vanish. Therefore

$$
 0\le P_U(m_N^2)-m_N^{2k}[u^k]P_U
                 \le x^{k+1}P_U(a^2).
$$

After gauge integration, the leading term is $m_N^{2k} Z'_q=x^k Z_0 e^{o_q(V)}$. Equations (3)–(4) show that the $L^1$ difference between the true sector density and this leading density, divided by its integral, is at most $e^{-2\gamma V+o_q(V)}$, since $Vm_N^2=e^{-2\gamma V+o(V)}$. This proves the relative partition estimate and the conditional estimate (2) by normalization. Subtracting just the constant term on the full gauge space gives the same $L^1$ upper relative to $Z_0$, from $0\le P_U(m_N^2)-P_U(0)\le xP_U(a^2)$. The charged event $q=1$ has mass $e^{-2\gamma V+o(V)}$ by (1) and zero probability under $\mu_0$, giving the matching unconditional total-variation lower.

For each integer $j\ge1$, on $|q|\ge j$ one has $P_U(m_N^2)\le x^jP_U(a^2)$. Equations (3)–(4) and the preceding normalization give $\limsup_N V^{-1}\log\mu_{m_N}(|q|\ge j)\le-2\gamma j$. The point probabilities from (1) give the matching lower at every fixed charge. These tail and point estimates prove the claimed good rate on the discrete integers. The mass here decreases exponentially in the number of fine cells; the subextensive factor $a^{2|q|}Z'_q/Z_0$ at fixed physical mass remains to be determined.
