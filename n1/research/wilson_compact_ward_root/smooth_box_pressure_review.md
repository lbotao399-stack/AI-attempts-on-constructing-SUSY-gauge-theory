# Independent review of the two residual sampling pressures

OpenAI Codex, independent internal mathematical reviewer, 4 December 2026. Wilson–Majorana B08/C14, [Issue 15](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15), input `63c9bb5fb938efe24113a77712321af9530d0b98`. Use the [smooth Schur matrices and charge orientations](smooth_box_ward.md), fixed mass $m=-a=-1/2592$, $V=N^4$ and $\beta=4\log N$.

**Pointwise comparison.** For invertible physical $D$ and residual $R$, Schur elimination gives $R^{-1}=I+SD^{-1}S$ and $D^{-1}=M^{-1}+M^{-1}SR^{-1}SM^{-1}$. For the corresponding descending singular-pair magnitudes $x$ of $D^{-1}$ and $y$ of $R^{-1}$, the singular-value inequalities for a bounded left or right factor and a bounded summand give
$$
 y\le1+2ax,\qquad ax\le1+2y.
$$
Hence $\max(1,ax/7)\le\max(1,y/3)\le\max(1,ax)$. Multiplication over pairs uses $|p_D|=p_M|p_R|$, where $p_M>0$. If $H_t$ clips each singular pair below $t$ up to $t$, this proves
$$
 H_{a/7}(D)\le p_M H_{1/3}(R)\le H_a(D).
$$
At a zero, add $\epsilon I$ to both $D$ and $M$ keeping $S$ fixed and avoiding the finitely many determinant roots. The accretive lower bound is at least $a$ all along this positive regularization. Passing to zero by continuity proves the same sandwich. For every $\eta>0$, $ax\le1+2y$ also yields $\max(1,a\eta x/(2+\eta))\le\max(1,\eta y)$. Consequently the absolute estimator for $2j$ orthonormal physical source rows, divided by $p_M H_\eta(R)$, is bounded by $[(2+\eta)/(a\eta)]^j$. This includes saturated fields. In the [physical clipping pressure theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/physical_clipping_pressure.md) the flat physical singular spectrum starts at $a$, so the per-site excess pressure for the $1/3$ comparator is between zero and $C(\beta^{-1/5}+N^{-1})$.

**Cost of the raw positive fast Pfaffian.** In the [balanced boxes](smooth_box_endpoint.md) put $\delta=a^2/(512\cdot204^2)$. On $E\le\delta V/(2\cdot51^4)$, at least $V/(2\cdot51^4)$ boxes have internal energy below $\delta$. Each supplies twelve eigenvectors of $S^2$ with eigenvalue exactly $2a$. Denote the corresponding orthogonal projection by $P$ and its rank by $r\ge6V/51^4$. The plateau inequality $W-2aI+S^2\ge0$ implies $M+M^\dagger-S^2\ge W$. The least singular value of $M^{-1}$ restricted to $\operatorname{ran}P$ is at least $1/10$ since $\|M\|\le10$. Thus, with $P_{\rm image}$ projecting on $M^{-1}\operatorname{ran}P$,
$$
 \operatorname{Tr}(I-R^\dagger R)\ge
 \operatorname{Tr}\big(W M^{-1}S^2(M^{-1})^\dagger\big)
 \ge (2a/100)\operatorname{Tr}(W P_{\rm image}).
$$
For $0<u\le1$, heat-kernel comparison with the free periodic scalar operator bounds the spin-color count below $u$ by $12e(1+N\sqrt u)^4\le288(1+Vu^2)$. Indeed $1-\cos(2\pi n/N)\ge8n^2/N^2$ for centered $n$, and the one-axis Gaussian sum is bounded by one plus its Gaussian integral. Take $u=1/(20\cdot51^2)$. For large $N$ the count is at most $r/2$, giving $\operatorname{Tr}(W P_{\rm image})\ge ur/2$. Since $R$ is a contraction, $|p_R|=\det(R^\dagger R)^{1/4}\le\exp[-\operatorname{Tr}(I-R^\dagger R)/4]$, including zeros.

The complementary high-energy event under the law with density proportional to $p_Me^{-\beta E}$ has probability at most $\exp[-\beta\delta V/(4\cdot51^4)+CV]$: extract the half-stiffness Wilson weight, use $p_M\le10^{6V}$, $Z_M\ge Z_m\ge(1-a)^{6V}Z_{\rm g}(\beta)$, and the pure partition ratio between $\beta/2$ and $\beta$. Therefore $Z_m/Z_M\le\mathbb E_M|p_R|\le e^{-c_aV}$ eventually. Conversely $Z_m/Z_M\ge[(1-a)/10]^{6V}$ by the same Fock floor and pointwise upper bound. Here $Z_m,Z_M$ are the original signed and fast positive partitions.

**Larger residual thresholds.** For each fixed $0<\epsilon<1/4$, remove the exceptional physical subspace of dimension at most $C_\epsilon(1+E)$ in the [Wilson square inequality](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/wilson_spectral_edge_count.md#L27-L41). Put $c=2(1-a)-\epsilon$. On its orthogonal complement $c\langle x,Wx\rangle\le\|Dx\|^2-a^2\|x\|^2$. For an auxiliary vector $v$ impose this on $x=M^{-1}Sv$, losing at most the same codimension. Then $Dx=SRv$, $v-Rv=Sx$, and the contraction identity gives $\|v\|^2-\|Rv\|^2\le2\langle x,Wx\rangle$. Set $z=\|Rv\|/\|v\|\le1$ for nonzero $v$. The reverse triangle inequality gives $\sqrt{2a}\|x\|\ge(1-z)\|v\|$. Keeping the mass term in the square estimate now yields
$$
 c(1-z^2)\le4az^2-a(1-z)^2,
 \qquad (z+1)\big[(c+3a)z-(c+a)\big]\ge0 .
$$
For each fixed $1/3<\eta<(2-a)/(2+a)$ take $\epsilon$ sufficiently small. Min–max gives $\#\{\sigma(R)<\eta\}\le C_\eta(1+E)$. Thus $H_\eta(R)/H_{1/3}(R)\le(3\eta)^{C_\eta(1+E)}$; the exponent counting individual dimensions also bounds the smaller exponent counting pairs. For each fixed $K>0$ and $\beta\ge 2K$, Hölder gives $\mathbb E_{H_a}e^{KE}\le(\mathbb E_{H_a}e^{\beta E/2})^{2K/\beta}\le e^{C_K V/\beta}$. The second bound follows from $H_a\le 10^{6V}$ and $\int H_a e^{-\beta E}\,dU\ge Z_m$ by the same pure half-stiffness and Fock estimates. It follows that the excess pressure per site relative to $Z_m$ is bounded above by $C_\eta(\beta^{-1/5}+N^{-1})$. The lower bound is zero because the comparator pointwise dominates $|p_D|$.

At $\eta=(2-a)/(2+a)$ the limiting excess per site is still zero: increasing any smaller threshold to this one increases the log partition by at most $6V$ times the logarithm of their ratio. Taking the volume limit first and the smaller threshold up to the endpoint proves the limit. The strictly smaller threshold $\sqrt{(1-a)/(1+a)}$ obeys the quantitative estimate, since the difference of the squared thresholds is $2a^3/[(2+a)^2(1+a)]>0$. The bounds on the sampling pressure and the absolute estimator leave the sign of the cutoff Ward determinant open.

**Finite check.** For $a=1/128$, $S=\operatorname{diag}(1/8,1/16)$, and $D=a\left(\begin{smallmatrix}-1&v\\-v&4\end{smallmatrix}\right)$ with $v=0,2,3,17$, I computed the two singular values from the exact quadratic characteristic polynomial of each squared matrix. Taking a direct sum with the transpose supplies the paired singular values. Both inequalities of the $1/3$ sandwich passed in exact arithmetic in all four cases, including $\det D=0$.
